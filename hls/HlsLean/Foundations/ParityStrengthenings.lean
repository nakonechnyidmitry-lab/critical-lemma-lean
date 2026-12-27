import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.HighOrderTwoSlotStability
import HlsLean.Foundations.Theorem2FullSpectrum
import HlsLean.Foundations.Theorem3iiStripCompletion
import HlsLean.Foundations.Theorem6IFTCompletion
import HlsLean.Foundations.LocalBianchiEgnell
import Lean.Util.CollectAxioms

/-!
# Extensions of the physical HLS statements

All public statements use the independent dictionary. The internal comparison
maps occur only in the proofs.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff

namespace HlsLean.ParityPolish
open PureBareCoreEquiv (toBare fromBare)
open private morse_of_orbit real_and_complex_ext from HlsLean.Foundations.BareSurfaceExtras

variable {n : ℕ}
set_option maxHeartbeats 1800000

section Mixed
open PureBare

/- The infimum over maximizing pairs agrees with the parametrized one.
We use the phase rigidity theorem in one direction and bilinearity in the other. -/

private theorem realCosts (e : BareExponents n) (cost : RF n → RF n → ℝ)
    (congr : ∀ {F G H K}, F =ᵐ[volume] H → G =ᵐ[volume] K → cost F G = cost H K) :
    sInf {d | ∃ F G, IsBareExtremalReal e F G ∧ d = cost F G} =
    sInf {d | ∃ (F G : RF n) (u v : ℝ), IsBareExtremal e F G ∧
      u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
      d = cost (fun x => u * F x) (fun y => v * G y)} := by
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨f, g, h, rfl⟩
    obtain ⟨ho, s, t, hs, ht, hf, hg⟩ :=
      ComplexExt.real_extremal_sign_rigidity (toBare e) (f := f) (g := g) h
    exact ⟨_, _, s, t, ho, hs, ht, congr hf hg⟩
  · rintro ⟨F, G, u, v, ho, hu, hv, rfl⟩
    have h : IsBareExtremalReal e F G := (real_and_complex_ext (e := toBare e) ho).1
    have sign : ∀ s ∈ ({-1, 1} : Set ℝ), ‖s‖ = 1 := by
      rintro s (rfl | hs)
      · simp
      · rw [Set.mem_singleton_iff] at hs
        simp [hs]
    have val : swFunctional n e.α e.β e.γ (fun x => u * F x) (fun y => v * G y) =
        (u * v) * swFunctional n e.α e.β e.γ F G := by
      change (∫ x, ∫ y, u * F x * (v * G y) * swKernel n e.α e.β e.γ x y) =
        (u * v) * ∫ x, ∫ y, F x * G y * swKernel n e.α e.β e.γ x y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    refine ⟨fun x => u * F x, fun y => v * G y,
      ⟨aemeasurable_const.mul h.1, aemeasurable_const.mul h.2.1,
      ?_, ?_, ?_⟩, rfl⟩
    · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
        rw [norm_mul, sign u hu, one_mul])).trans h.2.2.1
    · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun y => by
        rw [norm_mul, sign v hv, one_mul])).trans h.2.2.2.1
    · rw [val, ← ofReal_norm, norm_mul, norm_mul, sign u hu, sign v hv,
        one_mul, one_mul, ofReal_norm, h.2.2.2.2]

private theorem complexCosts (e : BareExponents n) (cost : CF n → CF n → ℝ)
    (congr : ∀ {F G H K}, F =ᵐ[volume] H → G =ᵐ[volume] K → cost F G = cost H K) :
    sInf {d | ∃ F G, IsBareExtremalComplex e F G ∧ d = cost F G} =
    sInf {d | ∃ (F G : RF n) (u v : ℂ), IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      d = cost (fun x => u * (F x : ℂ)) (fun y => v * (G y : ℂ))} := by
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨f, g, h, rfl⟩
    obtain ⟨ho, s, t, hs, ht, hf, hg⟩ :=
      ComplexExt.complex_extremal_phase_rigidity (toBare e) (f := f) (g := g) h
    exact ⟨_, _, s, t, ho, hs, ht, congr hf hg⟩
  · rintro ⟨F, G, u, v, ho, hu, hv, rfl⟩
    have h : IsBareExtremalComplex e (fun x => (F x : ℂ)) (fun y => (G y : ℂ)) :=
      (real_and_complex_ext (e := toBare e) ho).2
    have val : swFunctionalComplex e (fun x => u * F x) (fun y => v * G y) =
        (u * v) * swFunctionalComplex e (fun x => F x) (fun y => G y) := by
      change (∫ z : X n × X n, u * F z.1 * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) *
          (v * G z.2) ∂volume.prod volume) =
        (u * v) * ∫ z : X n × X n, (F z.1 : ℂ) * (swKernel n e.α e.β e.γ z.1 z.2 : ℂ) *
          (G z.2 : ℂ) ∂volume.prod volume
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    refine ⟨fun x => u * F x, fun y => v * G y,
      ⟨aemeasurable_const.mul h.1, aemeasurable_const.mul h.2.1,
      ?_, ?_, ?_⟩, rfl⟩
    · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
        rw [norm_mul, hu, one_mul])).trans h.2.2.1
    · exact (eLpNorm_congr_norm_ae (ae_of_all _ fun y => by
        rw [norm_mul, hv, one_mul])).trans h.2.2.2.1
    · rw [val, ← ofReal_norm, norm_mul, norm_mul, hu, hv,
        one_mul, one_mul, ofReal_norm, h.2.2.2.2]

private theorem realMazur (e : BareExponents n) (f g : RF n) :
    bareMazurDistSqReal e f g =
      sInf {r : ℝ | ∃ (F G : RF n) (u v : ℝ), IsBareExtremal e F G ∧
        u ∈ ({-1, 1} : Set ℝ) ∧ v ∈ ({-1, 1} : Set ℝ) ∧
        r = (∫ x, ‖bareMazurMap e.p (f x) - bareMazurMap e.p (u * F x)‖ ^ 2) +
            (∫ y, ‖bareMazurMap e.q (g y) - bareMazurMap e.q (v * G y)‖ ^ 2)} := by
  simp only [Real.norm_eq_abs, sq_abs]
  apply realCosts e (fun F G =>
    (∫ x, (bareMazurMap e.p (f x) - bareMazurMap e.p (F x)) ^ 2) +
    (∫ y, (bareMazurMap e.q (g y) - bareMazurMap e.q (G y)) ^ 2))
  intro F G H K h k
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [k] with y hy
    rw [hy]

private theorem complexMazur (e : BareExponents n) (f g : CF n) :
    bareMazurDistSqComplex e f g =
      sInf {r : ℝ | ∃ (F G : RF n) (u v : ℂ), IsBareExtremal e F G ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        r = (∫ x, ‖bareMazurMapComplex e.p (f x) - bareMazurMapComplex e.p (u * F x)‖ ^ 2) +
            (∫ y, ‖bareMazurMapComplex e.q (g y) - bareMazurMapComplex e.q (v * G y)‖ ^ 2)} := by
  apply complexCosts e (fun F G =>
    (∫ x, ‖bareMazurMapComplex e.p (f x) - bareMazurMapComplex e.p (F x)‖ ^ 2) +
    (∫ y, ‖bareMazurMapComplex e.q (g y) - bareMazurMapComplex e.q (G y)‖ ^ 2))
  intro F G H K h k
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [k] with y hy
    rw [hy]

/-- Remark on dual distances. Both terms in each infimum use the same
extremizer. The selected exponent is the smaller of the dual pair. -/
theorem pure_rem_2_dual_mixed_bound (e : BareExponents n) :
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
        bianchiEgnellDeficitComplex e f g) := by
  intro t N NC L LC
  obtain ⟨_,_,F,G,_,h,_⟩ := HighOrderGlobal.bare_theorem_1_all_orders (toBare e)
  obtain ⟨r,j⟩ := real_and_complex_ext (e := toBare e) h
  obtain ⟨K,k,H⟩ := PowerUpperAll.bare_mixed_quadratic_transfer (n := n) (E := ℝ) e.p e.q e.hp e.hq
  refine ⟨?_,fun _ _ _ _ _ _ _ hp f => PowerUpperAll.bare_dual_map_unit_mazur hp f,?_,?_,?_⟩
  · intro p hp
    have b : 0 < p-1 := by linarith
    dsimp [t]
    split
    · rename_i l
      exact ⟨(min_eq_left ((le_div_iff₀ b).mpr (by nlinarith))).symm,l⟩
    · rename_i l
      exact ⟨(min_eq_right ((div_le_iff₀ b).mpr (by nlinarith))).symm,
        (div_le_iff₀ b).mpr (by linarith)⟩
  · obtain ⟨c,_,hc,_,stab⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg (toBare e)
    refine ⟨c/K,div_pos hc k,?_⟩
    rintro f g ⟨a,b,p,q,i,j'⟩
    have h₁ := (H f g {z | IsBareExtremal e z.1 z.2} ⟨(F,G),h⟩ a b i j'
      (fun _ l => ⟨l.1,l.2.1,l.2.2.2.2.1,l.2.2.2.2.2.1⟩)).2
    simp only [Prod.exists,mem_ofPred_eq,Real.norm_eq_abs,sq_abs] at h₁
    exact h₁ _ _ hc (stab f g a b i j' p q).1
  · obtain ⟨c,_,hc,_,stab⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real (toBare e)
    refine ⟨c/K,div_pos hc k,?_⟩
    rintro f g ⟨a,b,i,j'⟩
    have h₁ := (H f g {z | IsBareExtremalReal e z.1 z.2} ⟨(F,G),r⟩ a.aemeasurable b.aemeasurable i j'
      (fun _ l => ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1⟩)).2
    have h₂ : c * bareMazurDistSqReal e f g ≤ bianchiEgnellDeficitReal e f g := by
      rw [realMazur]
      exact (stab f g a.aemeasurable b.aemeasurable i j').1
    simp only [Prod.exists,mem_ofPred_eq,Real.norm_eq_abs,sq_abs] at h₁
    exact h₁ _ _ hc h₂
  · obtain ⟨K',k',H'⟩ := PowerUpperAll.bare_mixed_quadratic_transfer (n := n) (E := ℂ) e.p e.q e.hp e.hq
    obtain ⟨c,_,hc,_,stab⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex (toBare e)
    refine ⟨c/K',div_pos hc k',?_⟩
    rintro f g ⟨a,b,i,j'⟩
    have h₁ := (H' f g {z | IsBareExtremalComplex e z.1 z.2} ⟨(_, _),j⟩ a.aemeasurable b.aemeasurable i j'
      (fun _ l => ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1⟩)).2
    have h₂ : c * bareMazurDistSqComplex e f g ≤ bianchiEgnellDeficitComplex e f g := by
      rw [complexMazur]
      exact (stab f g a.aemeasurable b.aemeasurable i j').1
    simp only [Prod.exists,mem_ofPred_eq] at h₁
    exact h₁ _ _ hc h₂

end Mixed

section Aligned
open Bare Global Unconditional BareBridge PowerSharpness Stability
open ComplexExt (swFunctionalComplex complexDeficit bareExtremal_euler_equations
  swProd_complex_integrable_of_memLp sharpSWConstant_toReal_pos)
open private unit_of_norm anchor_slots unit_cast cast_unit support_scalar mazur_int
  reflect_norm transpose rotated lp_slot sInf_bound inf_le_power exists_anchor
  from HlsLean.Foundations.PowerSharpnessAllOrders

/- Retain the real part in the supporting-plane estimate and in reflection.
Taking the absolute value here would discard the product of the phases. -/
private lemma support_re (e : BareExponents n) {F G : Space n → ℝ}
    (h : IsBareExtremal e F G) {f : Space n → ℂ} (hf : UnitLp volume e.p f) :
    (sharpSWConstant e).toReal *
      (1 - 2 * mazurDistSq volume e.p f (fun x => (F x : ℂ))) ≤
      (swFunctionalComplex e f (fun x => (G x : ℂ))).re := by
  obtain ⟨hF,hG⟩ := anchor_slots e h
  obtain ⟨hpos,hE,_⟩ := bareExtremal_euler_equations e h
  let A := fun x => (F x : ℂ)
  let r := fun x => (f x).re
  have hr : MemLp r (ENNReal.ofReal e.p) volume :=
    hf.1.of_le (Complex.continuous_re.comp_aestronglyMeasurable hf.1.1)
      (ae_of_all _ fun x => Complex.abs_re_le_norm (f x))
  have he : swFunctional n e.α e.β e.γ r G =
      (swFunctionalComplex e f (fun x => (G x : ℂ))).re := by
    have hi := swProd_complex_integrable_of_memLp e hf.1 (cast_unit hG).1
    rw [ComplexExt.swFunctional_eq_integral_prod e
      (ComplexExt.swProd_real_integrable_of_memLp e hr hG.1)]
    refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hi)
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [r, Complex.mul_re]
    ring
  rw [← he, swFunctional_eq_global_pairing, Global.Exponents.pairing]
  let C := (sharpSWConstant e).toReal
  have hC : 0 < C := sharpSWConstant_toReal_pos e
  have hA := cast_unit hF
  have h1 := moment_int e.p_pos hA.1
  have h2 := moment_int e.p_pos hf.1
  have h3 := mazur_int e.p_pos hf hA
  let T := fun x => ‖A x‖^e.p + (‖f x‖^e.p - ‖A x‖^e.p)/e.p -
      2*‖mazur e.p (f x) - mazur e.p (A x)‖^2
  have hint : Integrable T volume :=
    (h1.add ((h2.sub h1).div_const e.p)).sub (h3.const_mul 2)
  have hI : (∫ x, T x) = 1 - 2 * mazurDistSq volume e.p f A := by
    unfold T
    have h4 : Integrable (fun x => (‖f x‖^e.p - ‖A x‖^e.p)/e.p) volume :=
      (h2.sub h1).div_const e.p
    have h5 : Integrable (fun x => ‖A x‖^e.p + (‖f x‖^e.p - ‖A x‖^e.p)/e.p) volume :=
      h1.add h4
    rw [integral_sub h5 (h3.const_mul 2),
      integral_add h1 h4, integral_div, integral_sub h2 h1,
      integral_const_mul]
    change moment volume e.p A + (moment volume e.p f - moment volume e.p A)/e.p - _ = _
    rw [hA.2, hf.2, sub_self, zero_div, add_zero]
    rfl
  rw [← hI, ← integral_const_mul]
  refine integral_mono_ae (hint.const_mul C) (e.toGlobal.pairing_integrable hr hG.1) ?_
  filter_upwards [hpos,hE] with x hx hy
  change C * T x ≤ r x * e.toGlobal.potential e.β e.γ G x
  rw [hy, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (support_scalar e.hp hx.1 (f x)) hC.le

private lemma upper_re_left (e : BareExponents n) (hp : e.p ≤ 2)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    1 - (swFunctionalComplex e f g).re / (sharpSWConstant e).toReal ≤ 4 * (mazurDistSq volume e.p f (fun x => (F x : ℂ)) +
      mazurDistSq volume e.q g (fun x => (G x : ℂ))) := by
  let A := fun x => (F x : ℂ)
  let w := fun x => 2 * A x - f x
  have hA : UnitLp volume e.p A := cast_unit (anchor_slots e h).1
  have hw : MemLp w (ENNReal.ofReal e.p) volume := (hA.1.const_mul 2).sub hf.1
  have hC := sharpSWConstant_toReal_pos e
  have hs := support_re (swapExponents e) ((isBareExtremal_swap e F G).mpr h) hg
  rw [sharpSWConstant_swap, transpose] at hs
  have ht := reflect_norm e.hp hp hf (anchor_slots e h).1
    ((bareExtremal_euler_equations e h).1.mono fun _ hx => hx.1)
  have he : eLpNorm g (ENNReal.ofReal e.q) volume = 1 := by
    rw [hg.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr e.q_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal e.q_pos.le]
    change ENNReal.ofReal (moment volume e.q g ^ e.q⁻¹) = 1
    rw [hg.2, Real.one_rpow, ENNReal.ofReal_one]
  have hb : ‖swFunctionalComplex e w g‖ ≤
      (sharpSWConstant e).toReal * (1 + 4 * mazurDistSq volume e.p f A) := by
    have hsw := (MainUpgrades.bare_theorem_0_complex e w g hw hg.1).2
    rw [he, mul_one] at hsw
    have hk := ENNReal.toReal_mono (ENNReal.mul_ne_top (ComplexExt.sharpSWConstant_lt_top e).ne
      hw.2.ne) hsw
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left ht hC.le)
  have hlin : swFunctionalComplex e w g + swFunctionalComplex e f g =
      2 * swFunctionalComplex e A g := by
    unfold swFunctionalComplex
    rw [← integral_add (swProd_complex_integrable_of_memLp e hw hg.1)
      (swProd_complex_integrable_of_memLp e hf.1 hg.1), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [w]; ring
  have htri := congrArg Complex.re hlin
  rw [two_mul,Complex.add_re,Complex.add_re] at htri
  have hb' := (Complex.re_le_norm _).trans hb
  rw [← div_self hC.ne', ← sub_div, div_le_iff₀ hC]
  change (sharpSWConstant e).toReal *
    (1 - 2 * mazurDistSq volume e.q g (fun x => (G x : ℂ))) ≤ (swFunctionalComplex e A g).re at hs
  dsimp only [A] at hs hb' htri
  linarith only [hs,hb',htri]

private lemma upper_re_base (e : BareExponents n)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    1 - (swFunctionalComplex e f g).re / (sharpSWConstant e).toReal ≤ 4 * (mazurDistSq volume e.p f (fun x => (F x : ℂ)) +
      mazurDistSq volume e.q g (fun x => (G x : ℂ))) := by
  rcases min_lt_iff.mp e.min_pq_lt_two with hp|hq
  · exact upper_re_left e hp.le hf hg h
  have ht := upper_re_left (swapExponents e) hq.le hg hf ((isBareExtremal_swap e F G).mpr h)
  rw [transpose, sharpSWConstant_swap, add_comm] at ht
  exact ht


private lemma phase_error (e : BareExponents n)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g)
    {F G : Space n → ℝ} (h : IsBareExtremal e F G)
    {u v ζ : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hz : ‖ζ‖ = 1)
    (hz' : ζ * (‖swFunctionalComplex e f g‖ : ℂ) = swFunctionalComplex e f g)
    (hb : ‖swFunctionalComplex e f g‖ ≤ (sharpSWConstant e).toReal) :
    ‖ζ - u*v‖^2 ≤ 16 * (mazurDistSq volume e.p f (fun x => u * F x) +
      mazurDistSq volume e.q g (fun y => v * G y)) := by
  obtain ⟨hf',h1⟩ := rotated hu hf
  obtain ⟨hg',h2⟩ := rotated hv hg
  have hr := upper_re_base e hf' hg' h
  have he : swFunctionalComplex e (fun x => star u * f x) (fun x => star v * g x) =
      ζ * star (u*v) * (‖swFunctionalComplex e f g‖ : ℂ) := by
    rw [mul_right_comm, hz',star_mul]
    unfold swFunctionalComplex
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; ring)
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,h1,h2] at hr
  have hC := sharpSWConstant_toReal_pos e
  have uv : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,mul_one]
  have h0 := (abs_le.mp ((Complex.abs_re_le_norm (ζ * star (u*v))).trans
    (by rw [norm_mul,norm_star,hz,uv,mul_one])))
  rw [← div_self hC.ne',← sub_div,div_le_iff₀ hC] at hr
  rw [ComplexExt.complex_norm_sub_sq,hz,uv]
  apply le_of_mul_le_mul_right _ hC
  linarith only [hr,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h0.1),
    mul_nonneg (norm_nonneg (swFunctionalComplex e f g)) (sub_nonneg.mpr h0.2)]

private lemma change_phase {p : ℝ} (hp : 0 < p)
    {f : Space n → ℂ} (hf : UnitLp volume p f) {F : Space n → ℝ} (hF : UnitLp volume p F)
    {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    mazurDistSq volume p f (fun x => w * F x) ≤
      2 * mazurDistSq volume p f (fun x => u * F x) + 2 * ‖w-u‖^2 := by
  have i := mazur_int hp hf (unit_cast hF hu)
  have j := mazur_int hp hf (unit_cast hF hw)
  have k := moment_int hp hF.1
  have rot (z : ℂ) (hz : ‖z‖ = 1) (a : ℝ) :
      mazur p (z*a) = z * mazur p (a : ℂ) := by
    simp only [mazur,radial,norm_mul,hz,one_mul,Complex.real_smul]
    ring
  rw [← mul_one (2 * ‖w-u‖^2),← hF.2]
  unfold mazurDistSq moment
  rw [← integral_const_mul,← integral_const_mul,← integral_add (i.const_mul _) (k.const_mul _)]
  refine integral_mono j ((i.const_mul _).add (k.const_mul _)) fun x => ?_
  have ht := norm_sub_le_norm_sub_add_norm_sub (mazur p (f x)) (mazur p (u*F x)) (mazur p (w*F x))
  have he : ‖mazur p (u*F x) - mazur p (w*F x)‖^2 = ‖w-u‖^2 * ‖F x‖^p := by
    rw [rot u hu,rot w hw,← sub_mul,norm_mul,mul_pow,norm_sub_rev u w,mazur,
      norm_radial (half_pos hp),Complex.norm_real,← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  dsimp only
  nlinarith only [sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr ht,
    he,sq_nonneg (‖mazur p (f x) - mazur p (u*F x)‖ - ‖mazur p (u*F x) - mazur p (w*F x)‖)]

end Aligned

section Fixed
open private unit_of_norm anchor_slots unit_cast lp_slot sInf_bound inf_le_power exists_anchor
  from HlsLean.Foundations.PowerSharpnessAllOrders
open PureBare Stability

/-- Prescribe the product of the comparison phases. For a nonzero pairing
the hypothesis determines it uniquely. At zero every unit product works.
In particular one may use product one for a nonnegative real pairing. -/
theorem pure_section6_fixed_phase_product (e : BareExponents n) :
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
      c * d ζ f g ≤ D f g ∧ D f g ≤ 4 * d ζ f g ∧ c' * L ζ f g ≤ D f g := by
  intro D fixed d L
  obtain ⟨c,_,hc,_,stab⟩ := HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex (toBare e)
  let K := max (comparison 2 e.p) (comparison 2 e.q)
  have hp := (toBare e).p_pos
  have hq := (toBare e).q_pos
  have hk : 0 < K := (comparison_pos two_pos hp).trans_le (le_max_left _ _)
  have hc' : 0 < c/34 := by positivity
  refine ⟨c/34,c/34/K,hc',div_pos hc' hk,?_⟩
  rintro f g ⟨hf,hg,hfn,hgn⟩ ζ hz hz'
  have a := unit_of_norm hp hf.aemeasurable hfn
  have b := unit_of_norm hq hg.aemeasurable hgn
  have hb := ComplexExt.norm_swFunctionalComplex_le_sharp_of_unit (toBare e) hf hg hfn hgn
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor (toBare e)
  have hfix : fixed ζ (fun x => 1 * (F₀ x : ℂ)) (fun x => ζ * G₀ x) :=
    ⟨F₀,G₀,1,ζ,h₀,norm_one,hz,one_mul _,rfl,rfl⟩
  have hfree : c * bareMazurDistSqComplex e f g ≤ D f g ∧ D f g ≤ 4 * bareMazurDistSqComplex e f g := by
    rw [complexMazur]
    have h := stab f g hf.aemeasurable hg.aemeasurable hfn hgn
    exact ⟨h.1,h.2.1⟩
  have hmin : bareMazurDistSqComplex e f g ≤ d ζ f g := by
    rw [complexMazur]
    refine le_csInf ⟨_,_,_,hfix,rfl⟩ ?_
    rintro _ ⟨_,_,⟨F,G,u,v,h,hu,hv,_,rfl,rfl⟩,rfl⟩
    refine inf_le_power ⟨F,G,u,v,h,hu,hv,rfl⟩ ?_
    rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hmax : d ζ f g ≤ 34 * bareMazurDistSqComplex e f g := by
    rw [complexMazur]
    refine sInf_bound (by norm_num) ⟨_,F₀,G₀,1,1,h₀,norm_one,norm_one,rfl⟩ ?_
    rintro _ ⟨F,G,u,v,h,hu,hv,rfl⟩
    let w := ζ * star v
    have hw : ‖w‖ = 1 := by rw [show w = ζ * star v from rfl,norm_mul,norm_star,hz,hv,mul_one]
    have he : w*v = ζ := by
      rw [show w = ζ * star v from rfl,mul_assoc,mul_comm (star v),Complex.star_def,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,hv]; simp
    have hdist : ‖w-u‖ = ‖ζ - u*v‖ := by
      rw [← he,← sub_mul,norm_mul,hv,mul_one]
    have h₁ := phase_error (toBare e) a b (F := F) (G := G) h hu hv hz hz' hb
    have h₂ := change_phase hp a (anchor_slots (toBare e) h).1 hu hw
    rw [hdist] at h₂
    have h₃ : fixed ζ (fun x => w * F x) (fun y => v * G y) :=
      ⟨F,G,w,v,h,hw,hv,he,rfl,rfl⟩
    refine le_trans (inf_le_power ⟨_,_,h₃,rfl⟩ ?_) ?_
    · rintro _ ⟨_,_,_,rfl⟩
      exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    · have hn : 0 ≤ mazurDistSq volume e.q g (fun y => v * G y) :=
        integral_nonneg fun _ => sq_nonneg _
      change mazurDistSq volume e.p f (fun x => w * F x) + mazurDistSq volume e.q g (fun y => v * G y) ≤
        34 * (mazurDistSq volume e.p f (fun x => u * F x) + mazurDistSq volume e.q g (fun y => v * G y))
      linarith! only [h₁,h₂,hn]
  have hlo : c/34 * d ζ f g ≤ D f g := by
    linarith only [mul_le_mul_of_nonneg_left hmax hc.le,hfree.1]
  refine ⟨hmin,hmax,hlo,hfree.2.trans (by gcongr),?_⟩
  have hlp : L ζ f g ≤ K * d ζ f g := by
    refine sInf_bound hk ⟨_,_,_,hfix,rfl⟩ ?_
    rintro _ ⟨_,_,⟨F,G,u,v,h,hu,hv,he,rfl,rfl⟩,rfl⟩
    obtain ⟨hF,hG⟩ := anchor_slots (toBare e) h
    have h₁ := lp_slot e.hp a (unit_cast hF hu) (le_max_left _ (comparison 2 e.q))
    have h₂ := lp_slot e.hq b (unit_cast hG hv) (le_max_right (comparison 2 e.p) _)
    rw [mul_add]
    refine le_trans ?_ (add_le_add h₁ h₂)
    refine inf_le_power ⟨_,_,⟨F,G,u,v,h,hu,hv,he,rfl,rfl⟩,rfl⟩ ?_
    rintro _ ⟨_,_,_,rfl⟩
    exact add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  calc
    _ ≤ c/34/K * (K * d ζ f g) := mul_le_mul_of_nonneg_left hlp (div_pos hc' hk).le
    _ = c/34 * d ζ f g := by field_simp
    _ ≤ _ := hlo

end Fixed

section PhaseAccuracy
open Bare Global Unconditional BareBridge PowerSharpness Stability
open ComplexExt (swFunctionalComplex bareExtremal_euler_equations
  swProd_complex_integrable_of_memLp sharpSWConstant_toReal_pos)
open private anchor_value anchor_slots unit_cast cast_unit scaled_mazur mazur_int
  tangent_one transpose rotated norm_eq_power
  from HlsLean.Foundations.PowerSharpnessAllOrders
open private LocalBE.inverse_error LocalBE.coord LocalBE.slope LocalBE.plus_control LocalBE.plusMaz
  from HlsLean.Foundations.LocalBianchiEgnell
open Foundations.StabilityFull (mazurCostC_le_two_mul mazurCostC)

variable {p : ℝ} {f : Space n → ℂ} {F : Space n → ℝ}

/- Estimate a quarter-turn of an arbitrary increment. Only the imaginary
part of the first variation survives. The estimate is uniform even where
the reference density is small. -/
private lemma quarter_rem (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ z w : ℂ, ‖w-1‖ = ‖z-1‖ →
      ‖w‖^p ≤ 1 + p*((w-1).re + C*‖mazur p z-1‖^2) := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨K,hK,hk⟩ := LocalBE.plus_control hp
  obtain ⟨B,hB,hb⟩ := LocalBE.inverse_error hp
  let L := (2/p + 1) + 2*B
  let A := (1+p/2)*L*(1+L)^(p/2-1)
  have hl : 0 < L := by unfold L; positivity
  have ha : 0 < A := by unfold A; positivity
  let C := 2*((2+K)^2 + L^2 + A^2)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun z w hw => ?_⟩
  let d := ‖mazur p z - 1‖
  have hd : 0 ≤ d := norm_nonneg _
  have aux (h : 2 * ‖mazur p w-1‖^2 ≤ C*d^2) :
      ‖w‖^p ≤ 1 + p*((w-1).re + C*d^2) := by
    have h₀ := mazurCostC_le_two_mul hp w
    unfold mazurCostC at h₀
    rw [Complex.sub_re,Complex.one_re]
    have h₁ := mul_le_mul_of_nonneg_left (h₀.trans h) hp₀.le
    field_simp at h₁
    linarith
  rcases le_total 1 d with h|h
  · have he := hk z ‖w-1‖ (by rw [abs_of_nonneg (norm_nonneg _)]; exact hw.le)
    simp only [LocalBE.plusMaz,max_eq_right (norm_nonneg _)] at he
    have hv : ‖w‖ ≤ 1+‖w-1‖ := by
      have h₀ := norm_sub_norm_le w 1
      rw [norm_one] at h₀
      linarith
    have hu : ‖mazur p w-1‖ ≤ (2+K)*d := by
      refine (norm_sub_le _ _).trans ?_
      rw [mazur,norm_radial (half_pos hp₀),norm_one]
      have ht : (1+‖w-1‖)^(p/2)-1 ≤ K*d := (le_abs_self _).trans he
      linarith only [h,ht,Real.rpow_le_rpow (norm_nonneg _) hv (half_pos hp₀).le]
    apply aux
    have q := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [mul_pow] at q
    unfold C
    nlinarith only [q,mul_nonneg (sq_nonneg L) (sq_nonneg d),mul_nonneg (sq_nonneg A) (sq_nonneg d)]
  have hv : ‖w-1‖ ≤ L*d := by
    have e := hb z true
    have r := hb z false
    simp only [LocalBE.coord,LocalBE.slope,ite_true,Bool.false_eq_true,ite_false,one_mul] at e r
    have h₁ := (abs_sub_abs_le_abs_sub _ _).trans r
    have h₂ := (abs_sub_abs_le_abs_sub _ _).trans e
    rw [abs_mul,abs_of_pos (div_pos two_pos hp₀)] at h₁
    rw [hw]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hm : |(mazur p z-1).im| ≤ d := Complex.abs_im_le_norm _
    have hr : 2/p * |(mazur p z-1).re| ≤ 2/p*d :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    unfold L
    change _ ≤ B*d^2 at h₁ h₂
    linarith only [h₁,h₂,hm,hr,mul_le_mul_of_nonneg_left (show d^2 ≤ d by nlinarith) hB.le]
  by_cases h₂ : p ≤ 2
  · have ht := tangent_one hp h₂ (norm_nonneg w)
    have he : ‖w-1‖^2 = ‖w‖^2 - 1 - 2*(w-1).re := by
      rw [ComplexExt.complex_norm_sub_sq,norm_one,star_one,mul_one,Complex.sub_re,Complex.one_re]
      ring
    have hc' : L^2 ≤ C := by unfold C; nlinarith [sq_nonneg (2+K),sq_nonneg A]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rw [mul_pow,he] at hs
    change _ ≤ 1 + p * (_ + C*d^2)
    linarith only [ht,mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))) hp₀.le,
      mul_nonneg hp₀.le (mul_nonneg hc.le (sq_nonneg d))]
  · have ha' : 1 < p/2 := by linarith
    have hb' : max ‖w‖ ‖(1:ℂ)‖ ≤ 1+L := by
      have ht := hv.trans (mul_le_of_le_one_right hl.le h)
      rw [norm_one]
      have hh := norm_sub_norm_le w 1
      rw [norm_one] at hh
      exact max_le (by linarith) (by linarith)
    have hu : ‖mazur p w-1‖ ≤ A*d := by
      have h1 : radial (p/2) (1:ℂ) = 1 := by simp [radial]
      have q := radial_lipschitz ha' w (1:ℂ)
      rw [h1] at q
      refine q.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity))
        (Real.rpow_le_rpow (by positivity) hb' (by linarith : 0 ≤ p/2-1))
        (by positivity) (by positivity)).trans_eq ?_)
      unfold A
      ring
    apply aux
    have q := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [mul_pow] at q
    unfold C
    nlinarith only [q,mul_nonneg (sq_nonneg L) (sq_nonneg d),
      mul_nonneg (sq_nonneg (2+K)) (sq_nonneg d)]

private def overlap (p : ℝ) (z w : ℂ) := mazur p z * star (mazur p w)
private def correlation (p : ℝ) (f : Space n → ℂ) (F : Space n → ℝ) :=
  ∫ t, overlap p (f t) (F t)

private lemma quarter_point (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ (a : ℝ), 0 < a → ∀ z σ : ℂ, ‖σ‖ = 1 → σ.re = 0 →
      ‖(a:ℂ)+σ*(z-a)‖^p ≤ ‖(a:ℂ)‖^p + p*((σ * overlap p z a).re +
        C*‖mazur p z-mazur p (a:ℂ)‖^2) := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨B,hB,hb⟩ := LocalBE.inverse_error hp
  obtain ⟨C,hC,hc⟩ := quarter_rem hp
  refine ⟨B+C,add_pos hB hC,fun a ha z σ hs hr => ?_⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℂ, z = (a : ℂ)*v :=
    ⟨z/a,(mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr ha.ne')).symm⟩
  have h := hb v true
  simp only [LocalBE.coord,LocalBE.slope,ite_true,one_mul,Complex.sub_im,Complex.one_im,sub_zero] at h
  have h₀ : (σ*(v-1)).re - (σ*mazur p v).re ≤ B*‖mazur p v-1‖^2 := by
    rw [← Complex.sub_re,← mul_sub,Complex.mul_re,hr,zero_mul,zero_sub,Complex.sub_im,
      Complex.sub_im,Complex.one_im,sub_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_im_le_norm σ).trans_eq hs)).trans h
  have ht := hc v (1+σ*(v-1)) (by rw [add_sub_cancel_left,norm_mul,hs,one_mul])
  rw [add_sub_cancel_left] at ht
  have ho : overlap p (a*v) a = (a^p:ℝ) * mazur p v := by
    have hm (w : ℂ) : mazur p (a*w) = (a^(p/2):ℝ)*mazur p w := by
      have he : a ^ (p/2-1) * a = a ^ (p/2) := by
        rw [← Real.rpow_add_one ha.ne',sub_add_cancel]
      simp only [mazur,radial,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,
        Real.mul_rpow ha.le (norm_nonneg _),Complex.real_smul,Complex.ofReal_mul,← he]
      ring
    have he : mazur p (a:ℂ) = (a^(p/2):ℝ) := by simpa [mazur,radial] using hm 1
    rw [overlap,hm,he,Complex.star_def,Complex.conj_ofReal,mul_right_comm,← Complex.ofReal_mul,
      ← Real.rpow_add ha,add_halves]
  rw [show (a:ℂ)+σ*((a:ℂ)*v-a) = a*(1+σ*(v-1)) by ring,scaled_mazur v hp₀ ha,ho,
    mul_left_comm σ,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,
    Real.mul_rpow ha.le (norm_nonneg _)]
  have H := ht.trans (show _ ≤ 1 + p*((σ*mazur p v).re+(B+C)*‖mazur p v-1‖^2) by
    linarith only [mul_le_mul_of_nonneg_left h₀ hp₀.le])
  linarith only [mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ha.le p)]

private lemma mazur_norm_sq (hp : 0 < p) (z : ℂ) :
    ‖mazur p z‖^2 = ‖z‖^p := by
  rw [mazur,norm_radial (half_pos hp),← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),
    div_mul_cancel₀ _ two_ne_zero]

private lemma overlap_int (hp : 0 < p) (hf : UnitLp volume p f) (hF : UnitLp volume p F) :
    Integrable (fun t => overlap p (f t) (F t)) := by
  have a := radial_mem hp two_pos hf.1
  have b := radial_mem hp two_pos (cast_unit hF).1
  norm_num at a b
  exact a.integrable_mul b.star

private def testTurn (σ : ℂ) (f : Space n → ℂ) (F : Space n → ℝ) :=
  fun t => (F t:ℂ) + σ * (f t-F t)

private lemma test_mem (hf : UnitLp volume p f) (hF : UnitLp volume p F) (σ : ℂ) :
    MemLp (testTurn σ f F) (ENNReal.ofReal p) volume :=
  (cast_unit hF).1.add ((hf.1.sub (cast_unit hF).1).const_mul _)

private lemma turn_norm (hp : 1 < p) :
    ∃ C > (0:ℝ), ∀ {f : Space n → ℂ} {F : Space n → ℝ},
      UnitLp volume p f → UnitLp volume p F → (∀ᵐ t, 0 < F t) →
      (correlation p f F).im = 0 → ∀ σ : ℂ, ‖σ‖ = 1 → σ.re = 0 →
      (eLpNorm (testTurn σ f F) (ENNReal.ofReal p) volume).toReal ≤
        1+C*mazurDistSq volume p f (fun t => (F t:ℂ)) := by
  obtain ⟨C,hC,hc⟩ := quarter_point hp
  refine ⟨C,hC,?_⟩
  intro f F hf hF hpos hi σ hs hr
  have hp₀ := zero_lt_one.trans hp
  let A := fun t => (F t:ℂ)
  let w := testTurn σ f F
  let l := fun t => (σ*overlap p (f t) (F t)).re
  have hA := cast_unit hF
  have hw := test_mem hf hF σ
  have h₁ := moment_int hp₀ hw
  have h₂ := moment_int hp₀ hA.1
  have h₃ := mazur_int hp₀ hf hA
  have H := (overlap_int hp₀ hf hF).const_mul σ
  have hl : Integrable l := H.re
  have hz : (∫ t, l t) = 0 := by
    have e := Complex.reCLM.integral_comp_comm H
    change (∫ t, l t) = _ at e
    rw [e,integral_const_mul]
    change (σ*correlation p f F).re = _
    rw [Complex.mul_re,hr,hi,zero_mul,mul_zero,sub_zero]
  have hb : (∫ t, ‖w t‖^p) ≤
      ∫ t, ‖A t‖^p + p*(l t + C * ‖mazur p (f t) - mazur p (A t)‖^2) :=
    integral_mono_ae h₁ (h₂.add ((hl.add (h₃.const_mul C)).const_mul p))
      (hpos.mono fun t ht => hc _ ht (f t) σ hs hr)
  have ij : Integrable (fun t => l t + C * ‖mazur p (f t) - mazur p (A t)‖^2) :=
    hl.add (h₃.const_mul C)
  change Integrable (fun t => ‖A t‖ ^ p) at h₂
  change Integrable (fun t => ‖mazur p (f t) - mazur p (A t)‖ ^ 2) at h₃
  rw [integral_add h₂ (ij.const_mul p),integral_const_mul,
    integral_add hl (h₃.const_mul C),hz,zero_add,integral_const_mul] at hb
  change moment volume p w ≤ moment volume p A + p*(C * mazurDistSq volume p f A) at hb
  rw [hA.2] at hb
  have h0 := moment_nonneg volume p w
  have ht := rpow_one_add_le_one_add_mul_self (s := moment volume p w - 1)
    (by linarith) (one_div_pos.mpr hp₀).le ((div_le_one hp₀).mpr hp.le)
  rw [show 1+(moment volume p w-1) = moment volume p w by ring] at ht
  rw [norm_eq_power hp₀ hw,powerNorm]
  refine ht.trans (add_le_add le_rfl ?_)
  rw [one_div,inv_mul_le_iff₀ hp₀]
  change moment volume p w - 1 ≤ p * (C * mazurDistSq volume p f A)
  linarith only [hb]


private lemma turn_mazur {u : ℂ} (hu : ‖u‖ = 1) (p : ℝ) (z : ℂ) :
    mazur p (u*z) = u * mazur p z := by
  simp only [mazur,radial,norm_mul,hu,one_mul,Complex.real_smul]
  ring

private lemma corr_formula (hp : 0 < p) (hf : UnitLp volume p f) (hF : UnitLp volume p F)
    {u : ℂ} (hu : ‖u‖ = 1) :
    mazurDistSq volume p f (fun t => u * F t) = 2 - 2 * (star u * correlation p f F).re := by
  have hi := moment_int hp hf.1
  have hj := moment_int hp (cast_unit hF).1
  let a := fun t => ‖f t‖^p
  let b := fun t => ‖(F t:ℂ)‖^p
  let l := fun t => (star u * overlap p (f t) (F t)).re
  have h₀ := (overlap_int hp hf hF).const_mul (star u)
  have hl : Integrable l := h₀.re
  have h₁ : (∫ t, l t) = (star u * correlation p f F).re := by
    have he := Complex.reCLM.integral_comp_comm h₀
    rw [integral_const_mul] at he
    exact he
  have hab : Integrable (fun t => a t + b t) := hi.add hj
  have he : (∫ t, a t + b t) = 2 := by
    rw [integral_add hi hj]
    change moment volume p f + moment volume p (fun t => (F t:ℂ)) = 2
    rw [hf.2,(cast_unit hF).2,one_add_one_eq_two]
  rw [← h₁,← integral_const_mul]
  calc
    _ = ∫ t, (a t + b t) - 2*l t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [ComplexExt.complex_norm_sub_sq,mazur_norm_sq hp,mazur_norm_sq hp,norm_mul,hu,one_mul,
        turn_mazur hu,star_mul]
      unfold a b l overlap
      congr 3
      ring
    _ = _ := by rw [integral_sub hab (hl.const_mul 2),he]

private lemma opt_phase (hp : 0 < p) (hf : UnitLp volume p f) (hF : UnitLp volume p F) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (correlation p (fun t => star u * f t) F).im = 0 ∧
      ∀ v : ℂ, ‖v‖ = 1 →
        let d := fun w : ℂ => mazurDistSq volume p f (fun t => w * F t)
        d u ≤ d v ∧ d v ≤ d u + ‖v-u‖^2 := by
  let a := correlation p f F
  let u := ComplexExt.unitPhase a
  have hu : ‖u‖ = 1 := ComplexExt.unitPhase_norm _
  have he : u * (‖a‖:ℂ) = a := ComplexExt.unitPhase_mul_norm _
  have hw (v : ℂ) : star v * a = (u * star v) * (‖a‖:ℂ) := by
    rw [mul_comm u,mul_assoc,he]
  have ha : star u * a = (‖a‖:ℂ) := by
    rw [hw u,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    simp
  refine ⟨u,hu,?_,?_⟩
  · have h : correlation p (fun t => star u * f t) F = star u * a := by
      unfold a correlation
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      rw [overlap,turn_mazur (show ‖star u‖ = 1 by rw [norm_star,hu]),overlap,mul_assoc]
    rw [h,ha,Complex.ofReal_im]
  intro v hv d
  have h₀ : d u = 2-2*‖a‖ := by
    rw [show d u = _ from corr_formula hp hf hF hu,ha,Complex.ofReal_re]
  have h₁ : 0 ≤ d u := integral_nonneg fun _ => sq_nonneg _
  have h₂ : ‖a‖ ≤ 1 := by linarith
  have h₃ : (u * star v).re ≤ 1 := (Complex.re_le_norm (u * star v)).trans_eq (by rw [norm_mul,norm_star,hv,hu,mul_one])
  rw [h₀,show d v = _ from corr_formula hp hf hF hv,hw v,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,norm_sub_rev v u,ComplexExt.complex_norm_sub_sq,hu,hv]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h₃) (norm_nonneg a)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₂)]

private lemma hls_test (e : BareExponents n) {u v : Space n → ℂ}
    (hu : MemLp u (ENNReal.ofReal e.p) volume) (hv : UnitLp volume e.q v) :
    (swFunctionalComplex e u v).re ≤
      (sharpSWConstant e).toReal * (eLpNorm u (ENNReal.ofReal e.p) volume).toReal := by
  have he : eLpNorm v (ENNReal.ofReal e.q) volume = 1 := by
    rw [hv.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr e.q_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal e.q_pos.le]
    change ENNReal.ofReal (moment volume e.q v ^ e.q⁻¹) = 1
    rw [hv.2,Real.one_rpow,ENNReal.ofReal_one]
  have hsw := (MainUpgrades.bare_theorem_0_complex e u v hu hv.1).2
  rw [he,mul_one] at hsw
  have hk := ENNReal.toReal_mono (ENNReal.mul_ne_top (ComplexExt.sharpSWConstant_lt_top e).ne
    hu.2.ne) hsw
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at hk
  exact (Complex.re_le_norm _).trans hk

private lemma turn_transfer (e : BareExponents n) {F G : Space n → ℝ} (h : IsBareExtremal e F G)
    {f g : Space n → ℂ} (hf : UnitLp volume e.p f) (hg : UnitLp volume e.q g) (σ : ℂ) :
    let A := fun x => (F x:ℂ)
    let B := fun x => (G x:ℂ)
    swFunctionalComplex e (testTurn σ f F) g + swFunctionalComplex e A (testTurn σ g G) =
      σ*swFunctionalComplex e f g + swFunctionalComplex e A g +
      (1-σ)*swFunctionalComplex e A B := by
  intro A B
  obtain ⟨hF,hG⟩ := anchor_slots e h
  have a := (cast_unit hF).1
  have b := (cast_unit hG).1
  have i := swProd_complex_integrable_of_memLp e (test_mem hf hF σ) hg.1
  have j := swProd_complex_integrable_of_memLp e a (test_mem hg hG σ)
  have k := swProd_complex_integrable_of_memLp e hf.1 hg.1
  have m := swProd_complex_integrable_of_memLp e a hg.1
  have l := swProd_complex_integrable_of_memLp e a b
  unfold swFunctionalComplex
  rw [← integral_add i j,← integral_const_mul,← integral_const_mul,
    ← integral_add' (k.const_mul σ) m,← integral_add ((k.const_mul σ).add m) (l.const_mul (1-σ))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.add_apply,testTurn]
  ring

private lemma real_anchor (e : BareExponents n) {F G : Space n → ℝ} (h : IsBareExtremal e F G) :
    swFunctionalComplex e (fun t => (F t:ℂ)) (fun t => (G t:ℂ)) = ((sharpSWConstant e).toReal:ℂ) := by
  obtain ⟨hF,hG⟩ := anchor_slots e h
  have h₀ : swFunctional n e.α e.β e.γ F G = (sharpSWConstant e).toReal := anchor_value e h
  rw [← h₀,ComplexExt.swFunctional_eq_integral_prod e
    (ComplexExt.swProd_real_integrable_of_memLp e hF.1 hG.1),← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun t => by simp; ring)

private lemma centered_im (e : BareExponents n) :
    ∃ K > (0:ℝ), ∀ {F G : Space n → ℝ}, IsBareExtremal e F G →
    ∀ {f g : Space n → ℂ}, UnitLp volume e.p f → UnitLp volume e.q g →
    (correlation e.p f F).im = 0 → (correlation e.q g G).im = 0 →
    |(swFunctionalComplex e f g).im| ≤ (sharpSWConstant e).toReal *
      (K*(mazurDistSq volume e.p f (fun x => (F x:ℂ)) +
        mazurDistSq volume e.q g (fun t => (G t:ℂ)))) := by
  obtain ⟨A,hA,a⟩ := turn_norm (n := n) e.hp
  obtain ⟨B,hB,b⟩ := turn_norm (n := n) e.hq
  refine ⟨A+B+2,by positivity,?_⟩
  intro F G h f g hf hg hu hv
  obtain ⟨hF,hG⟩ := anchor_slots e h
  have pos := (bareExtremal_euler_equations e h).1
  let C := (sharpSWConstant e).toReal
  let X := fun x => (F x:ℂ)
  let Y := fun t => (G t:ℂ)
  let r := mazurDistSq volume e.p f X
  let s := mazurDistSq volume e.q g Y
  let J := swFunctionalComplex e f g
  have hc : 0 < C := sharpSWConstant_toReal_pos e
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have hs : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
  have h₀ := support_re (swapExponents e) ((isBareExtremal_swap e F G).mpr h) hg
  rw [sharpSWConstant_swap,transpose] at h₀
  change C * (1-2*s) ≤ (swFunctionalComplex e X g).re at h₀
  have test (σ : ℂ) (hw : ‖σ‖ = 1) (hi : σ.re = 0) :
      -σ.im * J.im ≤ C*((A+B+2)*(r+s)) := by
    have ha := (hls_test e (test_mem hf hF σ) hg).trans (mul_le_mul_of_nonneg_left
      (a hf hF (pos.mono fun _ k => k.1) hu σ hw hi) hc.le)
    have hb := hls_test (swapExponents e) (test_mem hg hG σ) (cast_unit hF)
    rw [sharpSWConstant_swap,transpose] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left
      (b hg hG (pos.mono fun _ k => k.2) hv σ hw hi) hc.le)
    have he := congrArg Complex.re (turn_transfer e h hf hg σ)
    rw [real_anchor e h,Complex.add_re,Complex.add_re,Complex.add_re,
      Complex.mul_re,hi,zero_mul,zero_sub,Complex.mul_re,Complex.sub_re,hi,
      Complex.one_re,sub_zero,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,one_mul] at he
    change (swFunctionalComplex e (testTurn σ f F) g).re ≤ C*(1+A*r) at ha
    change (swFunctionalComplex e X (testTurn σ g G)).re ≤ C*(1+B*s) at hb'
    change (swFunctionalComplex e (testTurn σ f F) g).re + (swFunctionalComplex e X (testTurn σ g G)).re =
      -(σ.im*J.im)+(swFunctionalComplex e X g).re+C at he
    linarith only [he,ha,hb',h₀,mul_nonneg hc.le (mul_nonneg hA.le hs),
      mul_nonneg hc.le (mul_nonneg (add_nonneg hB.le zero_le_two) hr)]
  have h₁ := test Complex.I Complex.norm_I Complex.I_re
  have h₂ := test (-Complex.I) (by simp) (by simp)
  change |J.im| ≤ C*((A+B+2)*(r+s))
  simp only [Complex.neg_im,Complex.I_im,neg_neg,one_mul,neg_mul] at h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₁,h₂⟩


private lemma phase_comparison {z : ℂ} {K d C r : ℝ}
    (hc : 0 < C) (hr : 0 ≤ r) (hr' : r ≤ C) (hz : ‖z‖ = 1)
    (h₁ : 1 - z.re * r / C ≤ 4*d) (h₂ : |z.im * r| ≤ C*(K*d)) :
    ‖z-1‖ ≤ (12+K)*d := by
  have a := abs_le.mp ((Complex.abs_im_le_norm z).trans_eq hz)
  have b := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  rw [← div_self hc.ne',← sub_div,div_le_iff₀ hc] at h₁
  have h₀ : C-r ≤ 4*d*C := by
    linarith only [h₁,mul_le_mul_of_nonneg_right b.2 hr]
  have hp : 1-z.re ≤ 8*d := by
    apply le_of_mul_le_mul_right _ hc
    linarith only [h₁,h₀,mul_le_mul_of_nonneg_right b.1 (sub_nonneg.mpr hr')]
  have hq : |z.im| ≤ (K+4)*d := by
    apply le_of_mul_le_mul_right _ hc
    rw [abs_mul,abs_of_nonneg hr] at h₂
    linarith only [h₂,h₀,mul_le_mul_of_nonneg_right (abs_le.mpr a) (sub_nonneg.mpr hr')]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.one_re,abs_of_nonpos (sub_nonpos.mpr b.2),
    Complex.sub_im,Complex.one_im,sub_zero]
  linarith only [hp,hq]

private lemma quadratic_inf {S : Set ℝ} (hn : S.Nonempty) (h : ∀ r ∈ S, 0 ≤ r)
    {K a : ℝ} (H : ∀ r ∈ S, a ≤ r + K*r^2) : a ≤ sInf S + K*(sInf S)^2 := by
  have f : ContinuousAt (fun r : ℝ => r + K*r^2) (sInf S) := by fun_prop
  by_contra! ha
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (f.eventually (gt_mem_nhds ha))
  obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) hε)
  have hx : r ∈ Metric.ball (sInf S) ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg
      (sub_nonneg.mpr (csInf_le ⟨0,fun _ u => h _ u⟩ hr))]
    linarith
  exact (H _ hr).not_gt (hball hx)

open private exists_anchor inf_le_power from HlsLean.Foundations.PowerSharpnessAllOrders
private lemma fourth_order (e : BareExponents n) :
    ∃ K > (0:ℝ), ∀ {f g : Space n → ℂ}, UnitLp volume e.p f → UnitLp volume e.q g →
    ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ * (‖swFunctionalComplex e f g‖:ℂ) = swFunctionalComplex e f g →
      ‖swFunctionalComplex e f g‖ ≤ (sharpSWConstant e).toReal →
    ∀ a : ℝ, (∀ (F G : Space n → ℝ) (u v : ℂ), IsBareExtremal e F G →
      ‖u‖ = 1 → ‖v‖ = 1 → u*v = ζ →
      a ≤ mazurDistSq volume e.p f (fun x => u*F x) +
        mazurDistSq volume e.q g (fun y => v*G y)) →
    a ≤ ComplexExt.complexMazurDistSq e f g + K*(ComplexExt.complexMazurDistSq e f g)^2 := by
  obtain ⟨K,hK,hI⟩ := centered_im e
  refine ⟨(12+K)^2,by positivity,?_⟩
  intro f g hf hg ζ hz hz' hC a ha
  obtain ⟨F₀,G₀,h₀⟩ := exists_anchor e
  unfold ComplexExt.complexMazurDistSq
  refine quadratic_inf ?_ ?_ ?_
  · exact ⟨_,F₀,G₀,1,1,h₀,norm_one,norm_one,rfl⟩
  · rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  rintro _ ⟨F,G,s,t,h,hs,ht,rfl⟩
  obtain ⟨hF,hG⟩ := anchor_slots e h
  obtain ⟨u,hu,a',U⟩ := opt_phase e.p_pos hf hF
  obtain ⟨v,hv,b',V⟩ := opt_phase e.q_pos hg hG
  let d := fun u v : ℂ => mazurDistSq volume e.p f (fun x => u*F x) +
    mazurDistSq volume e.q g (fun y => v*G y)
  have hs' : d u v ≤ d s t := add_le_add (U s hs).1 (V t ht).1
  obtain ⟨hf',hu'⟩ := rotated hu hf
  obtain ⟨hg',hv'⟩ := rotated hv hg
  have him := hI h hf' hg' a' b'
  have hre := upper_re_base e hf' hg' h
  let z := ζ * star (u*v)
  let r := ‖swFunctionalComplex e f g‖
  have he : swFunctionalComplex e (fun x => star u * f x) (fun x => star v * g x) =
      z * (r:ℂ) := by
    unfold z r
    rw [mul_right_comm,hz',star_mul]
    unfold swFunctionalComplex
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun w => by dsimp only; ring)
  rw [he,hu',hv',Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at him
  rw [he,hu',hv',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hre
  have hz₀ : ‖z‖ = 1 := by simp [z,hz,hu,hv]
  have hc : ‖z-1‖ ≤ (12+K)*d u v :=
    phase_comparison (sharpSWConstant_toReal_pos e) (norm_nonneg _) hC hz₀ hre him
  let w := z*u
  have hw : ‖w‖ = 1 := by simp [w,hz₀,hu]
  have hw' : w*v = ζ := by
    rw [show w*v = ζ * (u*v * star (u*v)) by unfold w z; ring,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,hu,hv]
    simp
  have hw₀ : ‖w-u‖ = ‖z-1‖ := by
    rw [show w-u = (z-1)*u by unfold w; ring,norm_mul,hu,mul_one]
  have h₁ : a ≤ d u v + ‖z-1‖^2 := by
    rw [← hw₀]
    unfold d
    exact (ha F G w v h hw hv hw').trans ((add_le_add_left (U w hw).2 _).trans_eq (by ring))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _)
    (hc.trans (mul_le_mul_of_nonneg_left hs' (by positivity))) 2
  rw [mul_pow] at h₂
  exact h₁.trans (add_le_add hs' h₂)

end PhaseAccuracy

section LocalAlignment
open PureBare

/- Two distances with the same zero set and a quadratic discrepancy of
their squares have the same punctured local coefficient. -/
private theorem local_transfer {T : Type} (unit : T → T → Prop)
    (D d b : T → T → ℝ) {K : ℝ} (hk : 0 < K)
    (H : ∀ x y, unit x y → 0 ≤ d x y ∧ d x y ≤ b x y ∧ b x y ≤ 34*d x y ∧
      b x y ≤ d x y + K*(d x y)^2 ∧ 0 ≤ D x y ∧ D x y ≤ 4*d x y) :
    localCoefficient unit D b = localCoefficient unit D d := by
  unfold localCoefficient
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real h
    obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and (eventually_lt_of_lt_liminf ha')).exists
    have hr₀ : 0 < r := hr
    apply ha.not_ge
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < r/6 by positivity))] with τ hτ hτ'
    apply le_sInf
    rintro _ ⟨x,y,hu,hp,ht,rfl⟩
    obtain ⟨_,h₁,h₂,_,hd,_⟩ := H x y hu
    have hb := hp.trans_le h₁
    have ht' := (Real.sqrt_le_left (mem_Ioi.mp hτ).le).mp (mem_Iic.mp ht)
    have ht₀ : Real.sqrt (b x y) ≤ r := (Real.sqrt_le_left hr₀.le).mpr (by
      have : τ*6 ≤ r := by linarith [show τ < r/6 from hτ']
      nlinarith only [h₂,ht',sq_nonneg τ,pow_le_pow_left₀
        (mul_nonneg (mem_Ioi.mp hτ).le (show (0:ℝ) ≤ 6 by norm_num)) this 2])
    refine hr'.le.trans ((sInf_le ?_).trans (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_left hd hp h₁)))
    exact ⟨x,y,hu,hb,ht₀,rfl⟩
  · by_contra! h
    obtain ⟨a,ha,h₁⟩ := EReal.exists_between_coe_real h
    obtain ⟨c,hac,hc⟩ := EReal.exists_between_coe_real h₁
    have hac' : a < c := EReal.coe_lt_coe_iff.mp hac
    obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and (eventually_lt_of_lt_liminf hc)).exists
    have hr₀ : 0 < r := hr
    apply ha.not_ge
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have hsmall : ∀ᶠ τ in 𝓝 (0:ℝ), 4*K*τ^2 < c-a :=
      (show ContinuousAt (fun τ : ℝ => 4*K*τ^2) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa using sub_pos.mpr hac'))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hsmall,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr₀)] with τ hτ ht' hτ'
    apply le_sInf
    rintro _ ⟨x,y,hu,hp,ht,rfl⟩
    obtain ⟨hd,h₂,h₃,h₄,_,h₅⟩ := H x y hu
    have hpd : 0 < d x y := by linarith
    have ht₀ := (Real.sqrt_le_left (mem_Ioi.mp hτ).le).mp (mem_Iic.mp ht)
    have ht₁ : Real.sqrt (d x y) ≤ r :=
      ((Real.sqrt_le_sqrt h₂).trans (mem_Iic.mp ht)).trans (le_of_lt hτ')
    have hs : c ≤ D x y / d x y := EReal.coe_le_coe_iff.mp (hr'.le.trans
      (sInf_le ⟨x,y,hu,hpd,ht₁,rfl⟩))
    have h₆ : c ≤ 4 := hs.trans ((div_le_iff₀ hpd).mpr h₅)
    have h₇ : a * b x y ≤ c * d x y := by
      have t : 4*K*d x y ≤ c-a :=
        (mul_le_mul_of_nonneg_left (h₂.trans ht₀) (by positivity : 0 ≤ 4*K)).trans ht'.le
      linarith only [mul_le_mul_of_nonneg_right t hd,
        mul_le_mul_of_nonneg_right (show a ≤ 4 from hac'.le.trans h₆) (sub_nonneg.mpr h₂),h₄]
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hp).mpr (h₇.trans ((le_div_iff₀ hpd).mp hs)))


open private unit_of_norm inf_le_power from HlsLean.Foundations.PowerSharpnessAllOrders

/-- With any choice of phase at a zero pairing, the phase constraint costs
at most fourth order in the Mazur distance. In particular the exact local
coefficient of the complex problem is unchanged. -/
theorem pure_section6_dual_mixed_and_fixed_phase (e : BareExponents n) :
    (type_of% (pure_rem_2_dual_mixed_bound e)) ∧
    (type_of% (pure_section6_fixed_phase_product e)) ∧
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
        (fun f g => d (ζ f g) f g) = c_locComplex e := by
  have H := pure_section6_fixed_phase_product e
  refine ⟨pure_rem_2_dual_mixed_bound e,H,?_⟩
  intro fixed d
  obtain ⟨K,hK,horder⟩ := fourth_order (toBare e)
  refine ⟨K,hK,fun ζ hζ => ?_⟩
  have h₄ (f g) (h : UnitC e f g) : d (ζ f g) f g ≤
      bareMazurDistSqComplex e f g + K * (bareMazurDistSqComplex e f g)^2 := by
    obtain ⟨hz,hz'⟩ := hζ f g h
    obtain ⟨hf,hg,hfn,hgn⟩ := h
    have a := unit_of_norm e.p_pos hf.aemeasurable hfn
    have b := unit_of_norm e.q_pos hg.aemeasurable hgn
    have hb := ComplexExt.norm_swFunctionalComplex_le_sharp_of_unit (toBare e) hf hg hfn hgn
    rw [complexMazur]
    refine horder a b _ hz hz' hb _ ?_
    intro F G u v h hu hv hw
    unfold d
    refine inf_le_power ⟨_,_,⟨F,G,u,v,h,hu,hv,hw,rfl,rfl⟩,rfl⟩ ?_
    rintro _ ⟨_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨h₄,local_transfer (UnitC e) (bianchiEgnellDeficitComplex e)
    (bareMazurDistSqComplex e) _ hK ?_⟩
  obtain ⟨c,_,hc,_,stab⟩ := H
  obtain ⟨_,_,_,_,full⟩ :=
    HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex (toBare e)
  intro f g h
  obtain ⟨hz,hz'⟩ := hζ f g h
  obtain ⟨l,r,hl,_⟩ := stab f g h (ζ f g) hz hz'
  have hn : 0 ≤ bareMazurDistSqComplex e f g := by linarith only [l,r]
  refine ⟨hn,l,r,h₄ f g h,(mul_nonneg hc.le (hn.trans l)).trans hl,?_⟩
  rw [complexMazur]
  exact (full f g h.1.aemeasurable h.2.1.aemeasurable h.2.2.1 h.2.2.2).2.1

end LocalAlignment

section Strong
open PureBare

/- A version of Scheffé with moving majorants. Truncation of the
nonnegative remainder at the limiting majorant gives an ordinary
dominated-convergence argument on the entire line. -/
private lemma moving_majorant {F H : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (fi : Integrable f) (fp : ∀ t, 0 ≤ f t) (ii : ∀ i, Integrable (F i))
    (lim : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (f t)))
    (mass : Tendsto (fun i => ∫ t, F i t) atTop (𝓝 (∫ t, f t)))
    (hm : ∀ i, AEStronglyMeasurable (H i) volume)
    (b : ∀ᶠ i in atTop, ∀ t, 0 ≤ H i t ∧ H i t ≤ F i t)
    (h : ∀ t, Tendsto (fun i => H i t) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, Integrable (H i)) ∧ Tendsto (fun i => ∫ t, H i t) atTop (𝓝 0) := by
  let R := fun i t => min (F i t - H i t) (f t)
  have bound (i) (hi : ∀ t, 0 ≤ H i t ∧ H i t ≤ F i t) (t) : ‖R i t‖ ≤ f t := by
    rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr (hi t).2) (fp t))]
    exact min_le_right _ _
  have rm (i) : AEStronglyMeasurable (R i) volume :=
    ((ii i).aestronglyMeasurable.sub (hm i)).inf fi.aestronglyMeasurable
  have l : Tendsto (fun i => ∫ t, R i t) atTop (𝓝 (∫ t, f t)) := by
    refine tendsto_integral_filter_of_dominated_convergence f (.of_forall rm)
      (b.mono fun i hi => ae_of_all _ (bound i hi)) fi (ae_of_all _ fun t => ?_)
    simpa only [sub_zero,min_self] using ((lim t).sub (h t)).min (tendsto_const_nhds (x := f t))
  have hi : ∀ᶠ i in atTop, Integrable (H i) :=
    b.mono fun i bi => (ii i).mono' (hm i) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (bi t).1]; exact (bi t).2)
  have d := mass.sub l
  rw [sub_self] at d
  refine ⟨hi,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (b.mono fun _ bi => integral_nonneg fun t => (bi t).1) ?_⟩
  filter_upwards [b,hi] with i bi hi
  have ri := fi.mono' (rm i) (ae_of_all _ (bound i bi))
  rw [← integral_sub (ii i) ri]
  exact integral_mono hi ((ii i).sub ri) (fun t => le_sub_comm.mpr (min_le_left _ _))

private lemma scheffe {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (fi : Integrable f) (fp : ∀ t, 0 ≤ f t) (ii : ∀ i, Integrable (F i))
    (ip : ∀ i t, 0 ≤ F i t) (lim : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (f t)))
    (mass : Tendsto (fun i => ∫ t, F i t) atTop (𝓝 (∫ t, f t))) :
    Tendsto (fun i => eLpNorm (fun t => F i t - f t) 1 volume) atTop (𝓝 0) := by
  have h := (moving_majorant (F := fun i t => F i t + f t) (H := fun i t => ‖F i t - f t‖)
    (fi.add fi) (fun t => add_nonneg (fp t) (fp t)) (fun i => (ii i).add fi)
    (fun t => (lim t).add_const _) (by
      rw [integral_add' fi fi]
      exact (mass.add_const _).congr fun i => (integral_add (ii i) fi).symm)
    (fun i => ((ii i).sub fi).norm.aestronglyMeasurable)
    (.of_forall fun i t => ⟨norm_nonneg _,by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ip i t],by linarith [fp t]⟩⟩)
    (fun t => by simpa using ((lim t).sub_const (f t)).norm)).2
  have l := (ENNReal.continuous_ofReal.tendsto _).comp h
  rw [ENNReal.ofReal_zero] at l
  exact l.congr fun i => by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact ofReal_integral_norm_eq_lintegral_enorm ((ii i).sub fi)

private lemma varying {a : ℕ → ℝ} {w : ℕ → C₀(ℝ,ℝ)} {b : ℝ} {u : C₀(ℝ,ℝ)}
    (pa : ∀ i, 0 < a i) (pb : 0 < b) (ha : Tendsto a atTop (𝓝 b))
    (hw : Tendsto w atTop (𝓝 u)) (pw : ∀ i t, 0 < w i t)
    (reg : TailsAndChart.Regular b u)
    (ii : ∀ i, Integrable (fun t => w i t ^ (a i + 1)))
    (hm : Tendsto (fun i => ∫ t, w i t ^ (a i + 1)) atTop (𝓝 (∫ t, u t ^ (b+1)))) :
    EnergyLimit a w b u ∧
    Tendsto (fun i => eLpNorm (fun t => w i t ^ (a i+1) / (∫ s, w i s ^ (a i+1)) -
      u t ^ (b+1) / (∫ s, u s ^ (b+1))) 1 volume) atTop (𝓝 0) := by
  let F := fun i t => w i t ^ (a i+1)
  let f := fun t => u t ^ (b+1)
  have fi : Integrable f := reg.energy
  have ip (i t) : 0 < F i t := Real.rpow_pos_of_pos (pw i t) _
  have fp (t) : 0 < f t := Real.rpow_pos_of_pos (reg.pos t) _
  have lu t := (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hw).tendsto_at t
  have l (t) : Tendsto (fun i => F i t) atTop (𝓝 (f t)) :=
    (lu t).rpow (ha.add_const 1) (Or.inl (reg.pos t).ne')
  have pos {g : ℝ → ℝ} (hi : Integrable g) (pg : ∀ t, 0 < g t) : 0 < ∫ t, g t := by
    apply (integral_pos_iff_support_of_nonneg (fun t => (pg t).le) hi).mpr
    rw [show Function.support g = univ from Set.eq_univ_of_forall (fun t => (pg t).ne')]
    simp
  have pm := pos fi fp
  have pm' (i) := pos (ii i) (ip i)
  refine ⟨⟨fi,ii,scheffe fi (fun t => (fp t).le) ii (fun i t => (ip i t).le) l hm,?_⟩,?_⟩
  · let B := fun t => u t ^ b + u t ^ (b+2)
    have ib : Integrable B := by
      obtain ⟨M,hM⟩ := reg.bdd
      apply reg.source.add
      apply (reg.source.mul_bdd (u.continuous.pow 2).aestronglyMeasurable
        (c := M^2) (ae_of_all _ fun t => by rw [Pi.pow_apply,norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM t) 2)).congr
      exact ae_of_all _ fun t => (Real.rpow_add_natCast (reg.pos t).ne' b 2).symm.trans (by norm_num)
    have bn (t) : 0 ≤ B t := add_nonneg (Real.rpow_pos_of_pos (reg.pos t) _).le
      (Real.rpow_pos_of_pos (reg.pos t) _).le
    let H := fun i t => ‖w i t - u t‖ ^ (a i+1)
    have p (i) := add_pos (pa i) zero_lt_one
    have bi : ∀ᶠ i in atTop, ∀ t, 0 ≤ H i t ∧ H i t ≤ F i t + B t := by
      filter_upwards [(ha.add_const 1).eventually (lt_mem_nhds (lt_add_one b)),
        (ha.add_const 1).eventually (gt_mem_nhds (show b+1 < b+2 by linarith))] with i h₁ h₂ t
      refine ⟨Real.rpow_nonneg (norm_nonneg _) _,?_⟩
      unfold H
      rw [Real.norm_eq_abs]
      rcases le_total (u t) (w i t) with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ (reg.pos t).le) (p i).le).trans
          (le_add_of_nonneg_right (bn t))
      rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      apply (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ (pw i t).le) (p i).le).trans
      apply le_add_of_nonneg_of_le (ip i t).le
      rcases le_total (u t) 1 with h|h
      · exact (Real.rpow_le_rpow_of_exponent_ge (reg.pos t) h h₁.le).trans
          (le_add_of_nonneg_right (Real.rpow_pos_of_pos (reg.pos t) _).le)
      exact (Real.rpow_le_rpow_of_exponent_le h h₂.le).trans
        (le_add_of_nonneg_left (Real.rpow_pos_of_pos (reg.pos t) _).le)
    have lj (t) : Tendsto (fun i => H i t) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,Real.zero_rpow (add_pos pb zero_lt_one).ne'] using
        ((lu t).sub_const (u t)).norm.rpow (ha.add_const 1) (Or.inr (add_pos pb zero_lt_one))
    obtain ⟨hi,ht⟩ := moving_majorant (F := fun i t => F i t + B t) (H := H)
      (fi.add ib) (fun t => add_nonneg (fp t).le (bn t)) (fun i => (ii i).add ib)
      (fun t => (l t).add_const _) (by
        rw [integral_add' fi ib]
        exact (hm.add_const _).congr fun i => (integral_add (ii i) ib).symm)
      (fun i => (((w i).continuous.sub u.continuous).norm.measurable.pow_const _).aestronglyMeasurable)
      bi lj
    have hp := add_pos pb zero_lt_one
    have lim := (ENNReal.continuous_ofReal.tendsto _).comp
      (ht.rpow ((ha.add_const 1).inv₀ hp.ne') (Or.inr (inv_pos.mpr hp)))
    rw [Real.zero_rpow (inv_pos.mpr hp).ne',ENNReal.ofReal_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hi] with i h
    have m : AEStronglyMeasurable (fun t => w i t - u t) volume :=
      ((w i).continuous.sub u.continuous).aestronglyMeasurable
    have pn := (ENNReal.ofReal_pos.mpr (p i)).ne'
    have mem := (integrable_norm_rpow_iff m pn ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (p i).le]; exact h)
    rw [mem.eLpNorm_eq_integral_rpow_norm pn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (p i).le]
    rfl
  · refine scheffe (fi.div_const _) (fun t => (div_pos (fp t) pm).le)
      (fun i => (ii i).div_const _) (fun i t => (div_pos (ip i t) (pm' i)).le)
      (fun t => (l t).div hm pm.ne') ?_
    simp_rw [integral_div]
    exact (hm.div hm pm.ne')

end Strong

section Compact
open Bare SmallWeightAndStrip Unconditional
open scoped Real
open private normalized_iff from HlsLean.Foundations.SmallWeightAndStrip
open private Data Data.mk Data.e Data.K Data.big Data.self Data.transpose Data.uw Data.low Data.small
  Limit.params Limit.sol Limit.energy Limit.fields Limit.mem Limit.rep Limit.reps Limit.ops Limit.compact Conv.p Conv.q
  arc_limit swap_orbit swap_system scaled Limit.dual
  from HlsLean.Foundations.Theorem3iiStripCompletion

section Physical
open Real (exp exp_pos)
open private exp_int from HlsLean.Foundations.Theorem3iiStripCompletion

private def ExpBound (u : C₀(ℝ, ℝ)) : Prop :=
  ∃ C > 0, ∃ k > 0, ∀ t, ‖u t‖ ≤ C * exp (-k * |t|)

/- Absorb the possible linear factor at resonance in half the decay rate. -/
private lemma expBound_of_tail {u : C₀(ℝ, ℝ)} {a b q C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hC : 0 < C) (hu : ∀ t, 0 < u t)
    (bound : ∀ t, u t ≤ C * (if 0 ≤ t then TailsAndChart.tail b (q*a) t
                             else TailsAndChart.tail a (q*b) (-t))) : ExpBound u := by
  let k := min (min b (q*a)) (min a (q*b)) / 2
  have hk : 0 < k := half_pos (lt_min (lt_min hb (mul_pos hq ha)) (lt_min ha (mul_pos hq hb)))
  have aux {d s x : ℝ} (h : 2*k ≤ min d s) (hx : 0 ≤ x) :
      TailsAndChart.tail d s x ≤ (1 + 1/k) * exp (-k*x) := by
    have base := (TailsAndChart.tail_sandwich (le_max_left 1 (d-s)) (le_max_right _ _) hx).2
    have lin : 1 + x ≤ (1 + 1/k) * exp (k*x) := by
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      exact add_le_add (Real.one_le_exp_iff.mpr (mul_nonneg hk.le hx))
        ((le_div_iff₀ hk).mpr (by linarith [Real.add_one_le_exp (k*x)]))
    refine base.trans ((mul_le_mul_of_nonneg_right lin (exp_pos _).le).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right h hx])) (by positivity)
  refine ⟨C * (1 + 1/k), by positivity, k, hk, fun t => ?_⟩
  rw [Real.norm_of_nonneg (hu t).le, mul_assoc]
  refine (bound t).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have eq : 2*k = min (min b (q*a)) (min a (q*b)) := by unfold k; ring
  split
  · rename_i ht
    rw [abs_of_nonneg ht]
    exact aux (eq.trans_le (min_le_left _ _)) ht
  · rename_i ht
    rw [abs_of_neg (lt_of_not_ge ht)]
    exact aux (eq.trans_le (min_le_right _ _)) (neg_nonneg.mpr (le_of_not_ge ht))

/- The singleton case of the spherical tail estimates underlying Proposition 2.
Only the limiting solution needs a bound, in both orientations. -/
private lemma limit_tails {e : BareExponents n} {z : Pair} (h : IsUnweightedSymmetric e)
    (a : e.α < 2) (t : normalized e z) : ExpBound z.1 ∧ ExpBound z.2 := by
  have tails := TailsAndChart.spherical_tails (p := fun _ : Unit => cylOfExponents e.toGlobal)
    (l := fun _ => (n:ℝ) - e.α) (Z := fun _ => z)
    (SecantSpectrum.standardPole_unit e.hn) (fun _ => e.A_pos) (fun _ => e.B_pos)
    (fun _ => ⟨e.P_pos,e.Q_pos,e.PQ_gt_one⟩) continuous_const continuous_const
    continuous_const continuous_const (fun _ => e.lam_pos) (fun _ => sub_lt_self _ e.hα_pos)
    continuous_const (fun _ _ _ => rfl) continuous_const (fun _ => (normalized_iff h a).mp t)
  obtain ⟨_,_,C,hC,ht⟩ := tails.2
  exact ⟨expBound_of_tail e.A_pos e.B_pos e.Q_pos hC t.1 (fun s => (ht () s).1.2),
    expBound_of_tail e.B_pos e.A_pos e.P_pos hC t.2.1 (fun s => (ht () s).2.2)⟩

/- A moving physical exponent tilts the limiting profile by exp ((aᵢ-a)t).
The exponents of the norms stay above one, so the tilted error to that power
has a single integrable exponential majorant for all sufficiently large i. -/
private lemma tilt_error {s d : ℕ → ℝ} {p : ℝ} {u : C₀(ℝ, ℝ)}
    (hs : ∀ i, 1 ≤ s i) (hp : 0 < p) (ls : Tendsto s atTop (𝓝 p))
    (ld : Tendsto d atTop (𝓝 0)) (hu : ExpBound u) :
    Tendsto (fun i => eLpNorm (fun t => (exp (d i * t) - 1) * u t)
      (ENNReal.ofReal (s i)) volume) atTop (𝓝 0) := by
  obtain ⟨C,hC,k,hk,b⟩ := hu
  let D := fun i t => (exp (d i * t) - 1) * u t
  let H := fun i t => ‖D i t‖ ^ s i
  have hm (i) : Continuous (D i) := by unfold D; fun_prop
  have hH (i) : AEStronglyMeasurable (H i) volume :=
    ((hm i).norm.measurable.pow_const _).aestronglyMeasurable
  have pos (i) : 0 < s i := zero_lt_one.trans_le (hs i)
  let M := (2*C) ^ p + 1
  have lk := half_pos hk
  let B := fun t => M * exp (-(k/2)*|t|)
  have ib : Integrable B := exp_int lk M
  have lm := (tendsto_const_nhds (x := 2*C)).rpow ls (Or.inl (by positivity))
  have dom : ∀ᶠ i in atTop, ∀ᵐ t, ‖H i t‖ ≤ B t := by
    filter_upwards [ld.eventually (Ioo_mem_nhds (neg_lt_zero.mpr lk) lk),
      lm.eventually (gt_mem_nhds (lt_add_one _))] with i hi mi
    have di : |d i| ≤ k/2 := abs_le.mpr ⟨hi.1.le, hi.2.le⟩
    filter_upwards with t
    have r : ‖D i t‖ ≤ 2*C * exp (-(k/2)*|t|) := by
      have h1 : exp (d i*t) ≤ exp (k/2*|t|) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right di (abs_nonneg _)))
      have h2 := Real.one_le_exp_iff.mpr (mul_nonneg lk.le (abs_nonneg t))
      have h3 : ‖exp (d i*t) - 1‖ ≤ 2 * exp (k/2*|t|) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_of_nonneg (exp_pos _).le, norm_one, two_mul]
        exact add_le_add h1 h2
      unfold D
      rw [norm_mul]
      refine (mul_le_mul h3 (b t) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.exp_add, show k/2*|t| + -k*|t| = -(k/2)*|t| by ring]
    unfold H B
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine (Real.rpow_le_rpow (norm_nonneg _) r (pos i).le).trans ?_
    rw [Real.mul_rpow (by positivity) (exp_pos _).le]
    have he := Real.rpow_le_rpow_of_exponent_ge (exp_pos _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lk.le)
        (abs_nonneg t))) (hs i)
    rw [Real.rpow_one] at he
    exact mul_le_mul mi.le he (by positivity) (by unfold M; positivity)
  have lim (t : ℝ) : Tendsto (fun i => H i t) atTop (𝓝 0) := by
    have l : Tendsto (fun i => D i t) atTop (𝓝 0) := by
      simpa only [zero_mul, Real.exp_zero, sub_self] using
        (((ld.mul_const t).rexp.sub_const 1).mul_const (u t))
    simpa only [norm_zero, Real.zero_rpow hp.ne'] using l.norm.rpow ls (Or.inr hp)
  have l := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) B
    (.of_forall hH) dom ib (ae_of_all _ lim)
  rw [integral_zero] at l
  have result := (ENNReal.continuous_ofReal.tendsto _).comp
    (l.rpow (ls.inv₀ hp.ne') (Or.inr (inv_pos.mpr hp)))
  rw [Real.zero_rpow (inv_pos.mpr hp).ne', ENNReal.ofReal_zero] at result
  refine result.congr' ?_
  filter_upwards [dom] with i bound
  have int := ib.mono' (hH i) bound
  have pn := (ENNReal.ofReal_pos.mpr (pos i)).ne'
  have mem := (integrable_norm_rpow_iff (hm i).aestronglyMeasurable pn ENNReal.ofReal_ne_top).mp
    (by rw [ENNReal.toReal_ofReal (pos i).le]; exact int)
  rw [mem.eLpNorm_eq_integral_rpow_norm pn ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos i).le]
  rfl

/- Polar integration with the Jacobian cancelled before taking the root.
The identity also holds when either extended norm is infinite. -/
private lemma polar_norm (hn : 1 ≤ n) {s a : ℝ} (hs : 0 < s) (ha : a*s = n)
    {f : ℝ → ℝ} (hf : Continuous f) :
    eLpNorm (fun y : Space n => exp (-(a * Real.log ‖y‖)) * f (Real.log ‖y‖))
      (ENNReal.ofReal s) volume =
    ENNReal.ofReal ((area n) ^ (1/s)) * eLpNorm f (ENNReal.ofReal s) volume := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g := fun r => ‖exp (-(a * Real.log r)) * f (Real.log r)‖ₑ ^ s
  have mg : Measurable g :=
    ((Real.measurable_log.const_mul a).neg.exp.mul
      (hf.measurable.comp Real.measurable_log)).enorm.pow_const _
  have cancel (t : ℝ) : ENNReal.ofReal (exp ((n : ℝ)*t)) * g (exp t) = ‖f t‖ₑ ^ s := by
    unfold g
    rw [Real.log_exp, Real.enorm_eq_ofReal_abs, abs_mul, Real.abs_exp,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (exp_pos _).le (abs_nonneg _)) hs.le,
      ← ENNReal.ofReal_mul (exp_pos _).le, Real.mul_rpow (exp_pos _).le (abs_nonneg _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add,
      show (n:ℝ)*t + -(a*t)*s = 0 by linear_combination -t * ha, Real.exp_zero, one_mul,
      Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
  have h0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le, ← ENNReal.ofReal_rpow_of_nonneg (area_pos hn).le (by positivity),
      area, ofReal_measureReal]
  change (∫⁻ y : Space n, g ‖y‖) ^ (1/s) = _
  rw [lintegral_radial_log mg, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  simp_rw [cancel]

private def physical (n : ℕ) (a : ℕ → ℝ) (w : ℕ → C₀(ℝ,ℝ)) (b : ℝ) (u : C₀(ℝ,ℝ)) :=
  Tendsto (fun i => eLpNorm
    (radial (n := n) (n / (a i + 1)) (w i) - radial (n / (b + 1)) u)
    (ENNReal.ofReal (a i + 1)) volume) atTop (𝓝 0)

private lemma physical_limit (hn : 1 ≤ n) {a : ℕ → ℝ} {w : ℕ → C₀(ℝ,ℝ)} {b : ℝ} {u : C₀(ℝ,ℝ)}
    (pa : ∀ i, 0 < a i) (pb : 0 < b) (ha : Tendsto a atTop (𝓝 b))
    (h : PureBare.EnergyLimit a w b u) (hu : ExpBound u) : physical n a w b u := by
  let s := fun i => a i + 1
  have hs (i) : 1 ≤ s i := le_add_of_nonneg_left (pa i).le
  have ps (i) := zero_lt_one.trans_le (hs i)
  have p := add_pos pb one_pos
  have ls : Tendsto s atTop (𝓝 (b+1)) := ha.add_const 1
  let d := fun i => n / s i - n / (b+1)
  have ld : Tendsto d atTop (𝓝 0) := by
    have l : Tendsto (fun i => (n:ℝ) / s i) atTop (𝓝 (n / (b+1))) := tendsto_const_nhds.div ls p.ne'
    simpa only [sub_self] using l.sub_const (n / (b+1))
  let F := fun i t => w i t - u t
  let G := fun i t => (exp (d i * t) - 1) * u t
  have cf (i) : Continuous (F i) := (w i).continuous.sub u.continuous
  have cg (i) : Continuous (G i) := by unfold G; fun_prop
  have lim : Tendsto (fun i => eLpNorm (F i - G i) (ENNReal.ofReal (s i)) volume) atTop (𝓝 0) := by
    have sum := h.2.2.2.add (tilt_error hs p ls ld hu)
    rw [add_zero] at sum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds sum (fun i => bot_le)
      (fun i => eLpNorm_sub_le (cf i).aestronglyMeasurable (cg i).aestronglyMeasurable
        (ENNReal.one_le_ofReal.mpr (hs i)))
  have coeff := (ENNReal.continuous_ofReal.tendsto _).comp
    ((tendsto_const_nhds (x := area n)).rpow
      ((tendsto_const_nhds (x := (1:ℝ))).div ls p.ne') (Or.inl (area_pos hn).ne'))
  have result := ENNReal.Tendsto.mul coeff (Or.inr ENNReal.zero_ne_top) lim (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at result
  refine result.congr fun i => ?_
  have eq : radial (n := n) (n / s i) (w i) - radial (n / (b+1)) u =
      fun y => exp (-(n / s i * Real.log ‖y‖)) * (F i - G i) (Real.log ‖y‖) := by
    funext y
    simp only [Pi.sub_apply, radial, F, G, d]
    generalize Real.log ‖y‖ = t
    rw [show -((n:ℝ)/(b+1)*t) = -(n/s i*t) + (n/s i - n/(b+1))*t by ring, Real.exp_add]
    ring
  exact (polar_norm hn (ps i) (div_mul_cancel₀ (n:ℝ) (ps i).ne')
    ((cf i).sub (cg i))).symm.trans (congrArg (fun f => eLpNorm f (ENNReal.ofReal (s i)) volume) eq.symm)

end Physical

private def strong (a : ℕ → ℝ) (w : ℕ → C₀(ℝ,ℝ)) (b : ℝ) (u : C₀(ℝ,ℝ)) :=
  PureBare.EnergyLimit a w b u ∧
  Tendsto (fun i => eLpNorm (fun t => w i t ^ (a i+1) / (∫ s, w i s ^ (a i+1)) -
    u t ^ (b+1) / (∫ s, u s ^ (b+1))) 1 volume) atTop (𝓝 0)

private theorem both_strong {E : ℕ → BareExponents n} {e : BareExponents n} {x : ℕ → Pair} {z : Pair}
    (h : IsUnweightedSymmetric e) (a : e.α < 2) (t : normalized e z)
    (hw : ∀ i, IsUnweightedSymmetric (E i)) (ha : ∀ i, (E i).α < 2)
    (s : ∀ i, normalized (E i) (x i))
    (p : Tendsto (fun i => (E i).P) atTop (𝓝 e.P))
    (q : Tendsto (fun i => (E i).Q) atTop (𝓝 e.Q))
    (l : Tendsto x atTop (𝓝 z)) (m : Tendsto (fun i => mass (E i) (x i)) atTop (𝓝 (mass e z))) :
    (strong (fun i => (E i).P) (fun i => (x i).1) e.P z.1 ∧
     strong (fun i => (E i).Q) (fun i => (x i).2) e.Q z.2) ∧
    (physical n (fun i => (E i).P) (fun i => (x i).1) e.P z.1 ∧
     physical n (fun i => (E i).Q) (fun i => (x i).2) e.Q z.2) := by
  obtain ⟨r,u,_,_,_,_,_,eq⟩ := fiber_regular_and_energy e.toGlobal ((normalized_iff h a).mp t)
  have g i := fiber_regular_and_energy (E i).toGlobal ((normalized_iff (hw i) (ha i)).mp (s i))
  have m' : Tendsto (fun i => ∫ t, (x i).1 t ^ ((E i).P + 1)) atTop (𝓝 (∫ t, z.1 t ^ (e.P+1))) := by
    simpa only [mass,mul_div_cancel_left₀ _ (area_pos e.hn).ne'] using m.div_const (area n)
  have first := varying (fun i => (E i).P_pos) e.P_pos p l.fst_nhds (fun i => (s i).1)
    r (fun i => (g i).1.energy) m'
  have second := varying (fun i => (E i).Q_pos) e.Q_pos q l.snd_nhds
    (fun i => (s i).2.1) u (fun i => (g i).2.1.energy) (by
      change (∫ t, z.1 t ^ (e.P+1)) = ∫ t, z.2 t ^ (e.Q+1) at eq
      rw [← eq]
      exact m'.congr fun i => (g i).2.2.2.2.2.2.2)
  obtain ⟨leftTail,rightTail⟩ := limit_tails h a t
  exact ⟨⟨first,second⟩,
    physical_limit e.hn (fun i => (E i).P_pos) e.P_pos p first.1 leftTail,
    physical_limit e.hn (fun i => (E i).Q_pos) e.Q_pos q second.1 rightTail⟩

variable {α : ℝ} {K : Set (ℝ × ℝ)} {M : ℕ}

/- Retain both strong limits when transporting the oriented compactness
theorem. In the second orientation the operator has to be adjointed too. -/
private def StrongOutcome (α : ℝ) (K : Set (ℝ × ℝ)) (M : ℕ) (E : ℕ → BareExponents n)
    (U V : ℕ → Space n → ℝ) : Prop :=
    ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Pair) (z : Pair)
        (T : ℕ → Operator) (A : Operator),
      StrictMono φ ∧ e.α = α ∧ IsUnweightedSymmetric e ∧ (e.P,e.Q) ∈ K ∧ min e.P e.Q ≤ 1 ∧
      Tendsto (fun i => ((E (φ i)).P,(E (φ i)).Q)) atTop (𝓝 (e.P,e.Q)) ∧
      (∀ i, SamePotentialOrbit (E (φ i))
        (radial (E (φ i)).a (x i).1) (radial (E (φ i)).b (x i).2) (U (φ i)) (V (φ i))) ∧
      (∀ i t, 0 < (x i).1 t ∧ 0 < (x i).2 t) ∧ (∀ t, 0 < z.1 t ∧ 0 < z.2 t) ∧
      Tendsto x atTop (𝓝 z) ∧
      (strong (fun i => (E (φ i)).P) (fun i => (x i).1) e.P z.1 ∧
       strong (fun i => (E (φ i)).Q) (fun i => (x i).2) e.Q z.2) ∧
      (physical n (fun i => (E (φ i)).P) (fun i => (x i).1) e.P z.1 ∧
       physical n (fun i => (E (φ i)).Q) (fun i => (x i).2) e.Q z.2) ∧
      IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
      indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
      Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
      (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
      Tendsto T atTop (𝓝 A) ∧
      Tendsto (fun i => √((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (√(e.P*e.Q) • A))

variable {E : ℕ → BareExponents n} {U V : ℕ → Space n → ℝ}

private theorem compact_right (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (b : ∀ i, indexAtMost (E i) (U i) (V i) M)
    {ι : ℕ → ℕ} (v : StrictMono ι) (q : ∀ i, (E (ι i)).Q ≤ 1) :
    StrongOutcome α K M E U V := by
  let D : ℕ → Data n := fun i => Data.mk (E (ι i)) (u (ι i)) ((a (ι i)).trans_lt (lt_min_iff.mp ho).1) (q i)
  have w : ∀ i, ∃ x, representsPair (Data.e (D i)) x (U (ι i)) (V (ι i)) ∧
      ∃ m ≤ M, radialIndex (Data.e (D i)) x m := by
    intro i
    simpa only [indexAtMost,centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,
      ite_eq_left (q i)] using b (ι i)
  choose x r j t ind using w
  obtain ⟨φ,d,z,T,A,sm,h,L,H⟩ := arc_limit (D := D) (x := x) (M := M) hp ho hc
    (fun i => a (ι i)) (fun i => k (ι i)) (fun i => (r i).1) (fun i => ⟨j i,t i,ind i⟩)
  have p : Tendsto (fun i => ((E (ι (φ i))).P,(E (ι (φ i))).Q)) atTop (𝓝 ((Data.e d).P,(Data.e d).Q)) :=
    (Conv.p (Limit.params L)).prodMk_nhds (Conv.q (Limit.params L))
  have extra := both_strong (Data.uw d) (Data.low d) (Limit.sol L) (E := fun i => (Data.e (D (φ i))))
    (x := x ∘ φ) (z := z) (fun i => Data.uw (D (φ i))) (fun i => Data.low (D (φ i))) (Limit.mem L)
    (Conv.p (Limit.params L)) (Conv.q (Limit.params L)) (Limit.fields L) (Limit.energy L)
  have rIndex : indexAtMost (Data.e d) (radial (Data.e d).a z.1) (radial (Data.e d).b z.2) M := by
    refine ⟨z,?_⟩
    simp only [centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,ite_eq_left (Data.small d)]
    exact ⟨(Data.self d) (Limit.sol L),H⟩
  have en : Tendsto (fun i => energy (E (ι (φ i))) (U (ι (φ i)))) atTop
      (𝓝 (energy (Data.e d) (radial (Data.e d).a z.1))) := by
    rw [(energy_eq_mass (Data.uw d) (Data.low d) ((Data.self d) (Limit.sol L))).1]
    exact (Limit.energy L).congr fun i =>
      (energy_eq_mass (Data.uw (D (φ i))) (Data.low (D (φ i))) (r (φ i))).1.symm
  refine ⟨ι ∘ φ,(Data.e d),x ∘ φ,z,T,A,v.comp sm,h,(Data.uw d),
    hc.isClosed.mem_of_tendsto p (Eventually.of_forall fun i => k (ι (φ i))),
    min_le_of_right_le (Data.small d),p,?_,?_,?_,Limit.fields L,extra.1,extra.2,
    normalized_solves (Data.uw d) (Data.low d) (Limit.sol L),rIndex,en,?_,?_,
    Limit.compact L,Limit.ops L,scaled p (Limit.ops L)⟩
  · exact fun i => (r (φ i)).2
  · exact fun i y => ⟨(Limit.mem L i).1 y,(Limit.mem L i).2.1 y⟩
  · exact fun y => ⟨(Limit.sol L).1 y,(Limit.sol L).2.1 y⟩
  · intro i
    have hi := Limit.reps L i
    simp only [Data.K,Data.e,Function.comp_apply,D] at hi
    exact hi
  · have hi := Limit.rep L
    rw [Data.K] at hi
    exact hi

open Papers.arxiv_2607_05922 in
private theorem compact_left (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (b : ∀ i, indexAtMost (E i) (U i) (V i) M)
    {ι : ℕ → ℕ} (v : StrictMono ι) (q : ∀ i, ¬ (E (ι i)).Q ≤ 1)
    (s : ∀ i, min (E i).P (E i).Q ≤ 1) :
    StrongOutcome α K M E U V := by
  let D : ℕ → Data n := fun i => Data.mk (E (ι i)).swap ⟨(u _).2,(u _).1⟩
    ((a (ι i)).trans_lt (lt_min_iff.mp ho).1) ((min_le_iff.mp (s _)).resolve_right (q i))
  have w : ∀ i, ∃ x, representsPair (Data.e (D i)) x (V (ι i)) (U (ι i)) ∧
      ∃ m ≤ M, radialIndex (Data.e (D i)) x m := by
    intro i
    simpa only [indexAtMost,centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,
      ite_eq_right (q i)] using b (ι i)
  choose x r j t ind using w
  obtain ⟨φ,d,z,T,A,sm,h,L,H⟩ := arc_limit (D := D) (x := x) (M := M) hp ho
    (hc.image continuous_swap) (fun i => a (ι i)) (fun i => ⟨_,k (ι i),rfl⟩)
    (fun i => (r i).1) (fun i => ⟨j i,t i,ind i⟩)
  have p : Tendsto (fun i => ((E (ι (φ i))).P,(E (ι (φ i))).Q)) atTop (𝓝 ((Data.e d).Q,(Data.e d).P)) :=
    (Conv.q (Limit.params L)).prodMk_nhds (Conv.p (Limit.params L))
  have extra := both_strong (Data.uw d) (Data.low d) (Limit.sol L) (E := fun i => (Data.e (D (φ i))))
    (x := x ∘ φ) (z := z) (fun i => Data.uw (D (φ i))) (fun i => Data.low (D (φ i))) (Limit.mem L)
    (Conv.p (Limit.params L)) (Conv.q (Limit.params L)) (Limit.fields L) (Limit.energy L)
  refine ⟨ι ∘ φ,(Data.e d).swap,fun i => (x (φ i)).swap,z.swap,
    fun i => ContinuousLinearMap.adjoint (T i),ContinuousLinearMap.adjoint A,
    v.comp sm,h,⟨(Data.uw d).2,(Data.uw d).1⟩,hc.isClosed.mem_of_tendsto p (Eventually.of_forall fun _ => k _),
    min_le_of_left_le (Data.small d),p,fun i => swap_orbit (r (φ i)).2,
    fun i y => ⟨((Limit.mem L) i).2.1 y,((Limit.mem L) i).1 y⟩,fun y => ⟨(Limit.sol L).2.1 y,(Limit.sol L).1 y⟩,
    (Limit.fields L).snd_nhds.prodMk_nhds (Limit.fields L).fst_nhds,
    extra.1.symm,extra.2.symm,swap_system (normalized_solves (Data.uw d) (Data.low d) (Limit.sol L)),?_,?_,
    fun i => (Data.transpose (D (φ i))) ((Limit.mem L) i) ((Limit.reps L) i),(Data.transpose d) (Limit.sol L) (Limit.rep L),
    Scout3HS.isCompactOperator_adjoint A (Limit.compact L),(Limit.dual L),scaled p (Limit.dual L)⟩
  · have j' : ¬ (Data.e d).swap.Q ≤ 1 := (Data.big d).not_ge
    refine ⟨z,?_⟩
    simp only [centered,orient,SmallWeightAndStrip.left,SmallWeightAndStrip.right,ite_eq_right j']
    exact ⟨(Data.self d) (Limit.sol L),H⟩
  · have m : energy (Data.e d).swap (radial (Data.e d).swap.a z.swap.1) = mass (Data.e d) z :=
      (energy_eq_mass (Data.uw d) (Data.low d) ((Data.self d) (Limit.sol L))).2.1
    rw [m]
    exact (Limit.energy L).congr fun i =>
      (energy_eq_mass (Data.uw (D (φ i))) (Data.low (D (φ i))) (r (φ i))).2.1.symm

private theorem compact (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (s : ∀ i, min (E i).P (E i).Q ≤ 1)
    (b : ∀ i, indexAtMost (E i) (U i) (V i) M) :
    StrongOutcome α K M E U V := by
  by_cases h : ∃ᶠ i in atTop, (E i).Q ≤ 1
  · obtain ⟨ι,v,q⟩ := extraction_of_frequently_atTop h
    exact compact_right hp ho hc a u k b v q
  obtain ⟨ι,v,q⟩ := extraction_of_eventually_atTop (not_frequently.mp h)
  exact compact_left hp ho hc a u k b v q s

private theorem full_compactness (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    (hc : IsCompact K) (a : ∀ i, (E i).α = α) (u : ∀ i, IsUnweightedSymmetric (E i))
    (k : ∀ i, ((E i).P,(E i).Q) ∈ K) (s : ∀ i, min (E i).P (E i).Q ≤ 1)
    (h : ∀ i, IsBarePotentialSystem (E i) (U i) (V i))
    (b : ∀ i, indexAtMost (E i) (U i) (V i) M) :
    ∃ (φ : ℕ → ℕ) (e : BareExponents n) (x : ℕ → Pair) (z : Pair)
        (T : ℕ → Operator) (A : Operator) (ρ : ℕ → ℝ) (y : ℕ → Space n),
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
      (strong (fun i => (E (φ i)).P) (fun i => (x i).1) e.P z.1 ∧
       strong (fun i => (E (φ i)).Q) (fun i => (x i).2) e.Q z.2) ∧
      (physical n (fun i => (E (φ i)).P) (fun i => (x i).1) e.P z.1 ∧
       physical n (fun i => (E (φ i)).Q) (fun i => (x i).2) e.Q z.2) ∧
      IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
      indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
      Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
      Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
        (𝓝 (∫ w : Space n, radial e.b z.2 w ^ (e.Q+1))) ∧
      (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
      hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
      Tendsto T atTop (𝓝 A) ∧
      Tendsto (fun i => √((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (√(e.P*e.Q) • A)) := by
  obtain ⟨φ,e,x,z,T,A,v,r,t,m,j,l,o,f,g,p,eL,phys,q,w,c,d⟩ := compact hp ho hc a u k s b
  choose ρ y pos _ left_eq right_eq using o
  have i : Tendsto (fun i => (E (φ i)).p) atTop (𝓝 e.p) := by
    simpa only [BareExponents.P,one_div,inv_inv,sub_add_cancel] using
      (l.fst_nhds.inv₀ e.P_pos.ne').add_const 1
  have i' : Tendsto (fun i => (E (φ i)).q) atTop (𝓝 e.q) := by
    simpa only [BareExponents.Q,one_div,inv_inv,sub_add_cancel] using
      (l.snd_nhds.inv₀ e.Q_pos.ne').add_const 1
  refine ⟨φ,e,x,z,T,A,ρ,y,v,r,t,m,j,l,i.prodMk_nhds i',
    fun n => ⟨pos n,left_eq n,right_eq n⟩,f,g,p,eL,phys,q,w,c,?_,d⟩
  have both {e : BareExponents n} {F G : Space n → ℝ}
      (eα : e.α = α) (uw : IsUnweightedSymmetric e) (sys : IsBarePotentialSystem e F G) :
      energy e F = ∫ w, G w ^ (e.Q+1) := by
    have low := eα.trans_lt (lt_min_iff.mp ho).1
    obtain ⟨x',hx⟩ := normalize_solution e uw low sys
    have eq := energy_eq_mass uw low hx
    exact eq.1.trans eq.2.1.symm
  rw [← both r t q]
  exact c.congr fun n => both (a (φ n)) (u _) (h _)

end Compact

section Strip
open PureBare

/-- One subsequence and a common normalization for both potentials, integral operators,
variable-exponent norms on physical space and on the log line, and probability
densities on the log line. -/
theorem pure_theorem_3ii_strong_varying_Lp (n : ℕ) :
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
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A))) := by
  intro energyLimit lag G radial energy normalized kernel hasKernel threshold σ radialIndex orient
  -- Transport the orientation once, before forming the centered profiles.
  have orientation : orient = fun e =>
      fromBare (if e.Q ≤ 1 then toBare e else (toBare e).swap) := by
    funext e
    dsimp only [orient]
    split <;> rfl
  rw [orientation]
  intro centered indexAtMost α hα K hc E U V M he hs sol idx
  obtain ⟨φ,e,data⟩ := full_compactness (E := fun i => toBare (E i)) (U := U) (V := V) (M := M)
    hα.1 (lt_min (lt_min_iff.mp hα.2).1 (by linarith [(lt_min_iff.mp hα.2).2])) hc (fun i => (he i).1.1) (fun i => (he i).1.2) (fun i => (he i).2) hs sol idx
  exact ⟨φ,fromBare e,data⟩

end Strip

section Spectrum
open PureBare
open UnweightedCentering Unconditional
open private Frame Frame.S Frame.c Frame.w Frame.hu Frame.hv Frame.test Frame.C
  Frame.facts Frame.liftU Frame.liftV Frame.radialV Frame.cLift
  chooseFrame moveMorse radialPeak from HlsLean.Foundations.Theorem2FullSpectrum

section Hilbert
variable {E F H J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma sq_numbers (T : E →L[ℝ] F) (j : ℕ) : sqSV T j = (T.singularValue j : ℝ)^2 := by
  unfold sqSV
  apply congrArg (fun a : ℝ => a ^ 2)
  have rank (L : E →L[ℝ] F) :
      (FiniteDimensional ℝ (LinearMap.range L.toLinearMap) ∧
        Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ j) ↔ L.rank ≤ j := by
    change _ ↔ Module.rank ℝ (LinearMap.range L.toLinearMap) ≤ j
    constructor
    · rintro ⟨h,k⟩
      rw [← Module.finrank_eq_rank]
      exact_mod_cast k
    · intro h
      have t := Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
      refine ⟨t,?_⟩
      rw [← Module.finrank_eq_rank] at h
      exact_mod_cast h
  simp only [← and_assoc,rank]
  apply le_antisymm
  · have lo : BddBelow {r : ℝ | ∃ L : E →L[ℝ] F, L.rank ≤ j ∧ r = ‖T-L‖} := by
      refine ⟨0,?_⟩
      rintro _ ⟨_,_,rfl⟩
      exact norm_nonneg _
    by_contra! hh
    have pos := (NNReal.coe_nonneg _).trans hh.le
    obtain ⟨R,hr,h⟩ := ContinuousLinearMap.exists_rank_le_nnnorm_sub_lt
      (T := T) (n := j) (c := ⟨_,pos⟩) (NNReal.coe_lt_coe.mp hh)
    exact (NNReal.coe_lt_coe.mpr h).not_ge (csInf_le lo ⟨R,hr,rfl⟩)
  · refine le_csInf ⟨_,0,by simp,rfl⟩ ?_
    rintro _ ⟨L,k,rfl⟩
    exact NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_sub k)

private lemma iso_back (I : E →ₗᵢ[ℝ] H) (x : E) : (I.toContinuousLinearMap†) (I x) = x :=
  DFunLike.congr_fun I.adjoint_comp_self x

private lemma extended_numbers (I : E →ₗᵢ[ℝ] H) (J' : F →ₗᵢ[ℝ] J) (T : E →L[ℝ] F) (j : ℕ) :
    (J'.toContinuousLinearMap.comp (T.comp (I.toContinuousLinearMap†))).singularValue j =
      T.singularValue j := by
  have a : ‖I.toContinuousLinearMap†‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact I.norm_toContinuousLinearMap_le
  have b : ‖J'.toContinuousLinearMap†‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact J'.norm_toContinuousLinearMap_le
  refine le_antisymm (ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one
    J'.norm_toContinuousLinearMap_le a T j) ?_
  let R := J'.toContinuousLinearMap.comp (T.comp (I.toContinuousLinearMap†))
  have he : (J'.toContinuousLinearMap†).comp (R.comp I.toContinuousLinearMap) = T := by
    ext1 x
    change (J'.toContinuousLinearMap†) (J' (T ((I.toContinuousLinearMap†) (I x)))) = T x
    rw [iso_back,iso_back]
  exact (congrArg (fun U : E →L[ℝ] F => U.singularValue j) he).symm.le.trans
    (ContinuousLinearMap.singularValue_comp_comp_le_of_norm_le_one b
      I.norm_toContinuousLinearMap_le R j)

omit [CompleteSpace E] [CompleteSpace F] in
private lemma second_number (T : E →L[ℝ] F) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪y,x⟫_ℝ = 0) (ht : ‖T x‖ = 1) (hu : ‖T y‖ ≤ 1)
    (orth : ⟪T x,T y⟫_ℝ = 0)
    (peak : ∀ z : E, ⟪z,x⟫_ℝ = 0 → ‖z‖ = 1 → ‖T z‖^2 ≤ ‖T y‖^2) :
    (T.singularValue 1 : ℝ) = ‖T y‖ := by
  apply le_antisymm
  · let S := Submodule.span ℝ ({x} : Set E)
    have hr : Module.rank ℝ S ≤ 1 := by simpa using rank_span_le (R := ℝ) ({x} : Set E)
    refine (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_comp_orthogonal hr)).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    change ‖T (z : E)‖ ≤ ‖T y‖ * ‖(z : E)‖
    have h : ⟪(z : E),x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp z.property _ (Submodule.subset_span rfl)
    by_cases hz : (z : E) = 0
    · simp [hz]
    have hp := norm_pos_iff.mpr hz
    have h₁ := peak (‖(z : E)‖⁻¹ • (z : E)) (by rw [real_inner_smul_left,h,mul_zero])
      (by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne'])
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le] at h₁
    have hl := (sq_le_sq₀ (mul_nonneg (inv_pos.mpr hp).le (norm_nonneg _)) (norm_nonneg _)).mp h₁
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hp).mp hl
  · let v : Fin 2 → E := ![x,y]
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [v,hx,hy,ho,show ⟪x,y⟫_ℝ = 0 by rw [real_inner_comm,ho]]
    refine T.le_singularValue_of_linearIndependent hv.linearIndependent
      (Compactness.coercive_on_span_orthonormal hv T (norm_nonneg _) ?_ ?_)
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact orth
      · rw [real_inner_comm]; exact orth
      · exact (hij rfl).elim
    · intro i
      fin_cases i
      · exact hu.trans_eq ht.symm
      · exact le_rfl

end Hilbert

open private unit_norm from HlsLean.Foundations.SecantSpectrum

/-- The two approximation numbers that decide whether there is exactly
one level strictly above the radial threshold. -/
private lemma first_two {e : Bare.BareExponents n} (S : CenteredSolution e.toGlobal) :
    1 ≤ (S.radOp.singularValue 0 : ℝ) ∧
    (S.radOp.singularValue 1 : ℝ)^2 = S.cylSecond := by
  have := S.radMu_prob
  have := S.radNu_prob
  let a := Riesz.unitFn S.radMu
  let b := Riesz.unitFn S.radNu
  have ha : ‖a‖ = 1 := unit_norm S.radMu
  have hb : ‖b‖ = 1 := unit_norm S.radNu
  have hba : S.radOp b = a := Riesz.row_unit S.radLaw S.radOp_represents
  have hab : (S.radOp†) a = b := Riesz.col_unit S.radLaw S.radKernel_meas
    (.of_forall fun r => .of_forall (S.radKernel_nonneg r)) S.radOp_represents
  obtain ⟨f,hf,hn,hsz,hlt,hmax⟩ := radialPeak S
  have cen (g : Riesz.L2 S.radMu) : ⟪g,a⟫_ℝ = 0 ↔ Riesz.Centered g := by
    unfold a Riesz.Centered
    rw [Riesz.unit_inner]
  constructor
  · have h := S.radOp.le_opNorm b
    rw [hb,hba,ha,mul_one] at h
    rw [ContinuousLinearMap.singularValue_zero,coe_nnnorm]
    exact h
  · have h₀ := (cen f).mpr hf
    have h₁ : ‖(S.radOp†) f‖ ≤ 1 := by nlinarith only [hsz,hlt]
    have h₂ : ⟪(S.radOp†) a,(S.radOp†) f⟫_ℝ = 0 := by
      rw [hab,ContinuousLinearMap.adjoint_inner_right,hba,real_inner_comm,h₀]
    have h := second_number (S.radOp†) a f ha hn h₀ (by rw [hab,hb]) h₁ h₂
      (fun z hz h => (hmax z ((cen z).mp hz) h).1.trans_eq hsz.symm)
    rw [← LeftEdge.adjoint_numbers S.radOp 1,h,hsz]

private lemma center_of_radial {c : X n} {U : RF n} (h : RadAt c U) :
    ∀ᵐ y, U (y+c) = U (-y+c) := by
  obtain ⟨g,_,hg⟩ := h
  have a := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hg
  filter_upwards [a,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae a] with y hy hy'
  rw [hy,hy',add_sub_cancel_right,add_sub_cancel_right,norm_neg]

open private Thm2Spec.law from HlsLean.Foundations.Theorem2FullSpectrum

set_option maxHeartbeats 650000 in
private lemma physical_index {e : BareExponents n} {U V : RF n}
    (hs : IsBarePotentialSystem e U V) : RadialMorseTest e U V ↔ HasIndex e U V 1 := by
  obtain ⟨A⟩ := chooseFrame (toBare e) (U := U) (V := V) hs
  have eqP : law e.P U = Thm2Spec.law (toBare e).P U := rfl
  have eqQ : law e.Q V = Thm2Spec.law (toBare e).Q V := rfl
  simp only [HasIndex,Physical,CountAbove,Forward,Backward,LU,LV,eqP,eqQ]
  let S := Frame.S A
  let c := Frame.c A
  let I := Frame.liftV A
  let J := Frame.liftU A
  let C := Frame.C A
  let R := J.toContinuousLinearMap.comp (S.radOp.comp (I.toContinuousLinearMap†))
  have hrad (k : Lp ℝ 2 (Thm2Spec.law (toBare e).Q V)) : RadAt c k ↔ ∃ g, I g = k := Frame.radialV A k
  have aeR (k : Lp ℝ 2 (Thm2Spec.law (toBare e).Q V)) (h : RadAt c k) : R k = C k := by
    obtain ⟨g,rfl⟩ := (hrad _).mp h
    change J (S.radOp ((I.toContinuousLinearMap†) (I g))) = C (I g)
    rw [iso_back]
    exact (Frame.cLift A g).symm
  have zero (k : Lp ℝ 2 (Thm2Spec.law (toBare e).Q V)) (h : OffRad c k) : R k = 0 := by
    have hj : (I.toContinuousLinearMap†) k = 0 := by
      apply ext_inner_right ℝ
      intro g
      rw [inner_zero_left,ContinuousLinearMap.adjoint_inner_left]
      exact h _ ((hrad _).mpr ⟨g,rfl⟩)
    simp only [R,ContinuousLinearMap.comp_apply,hj,map_zero]
  obtain ⟨w,u,v,pu,pv,co,_,row,col,lr,rl⟩ := Frame.facts A hs
  have sv (j) : sqSV R j = (S.radOp.singularValue j : ℝ)^2 := by
    rw [sq_numbers,show R.singularValue j = _ from extended_numbers I J S.radOp j]
  obtain ⟨h₀,h₁⟩ := first_two S
  have ht : 1 < e.P * e.Q := (toBare e).PQ_gt_one
  have hsecond : sqSV R 1 = S.cylSecond := (sv 1).trans h₁
  constructor
  · intro test
    have h : e.P*e.Q*S.cylSecond = 1 := Frame.test A test
    refine ⟨c,C,R,C†,⟨hs,w,u,v,pu,pv,co,(S.radOp_compact.comp_clm
      (I.toContinuousLinearMap†)).clm_comp J.toContinuousLinearMap,
      row,col,fun k h => (ContinuousLinearMap.adjoint_inner_right C k h).symm,fun k hk => ⟨aeR k hk,lr k hk⟩,zero,rl⟩,
      fun j => ?_⟩
    cases j with
    | zero =>
      change 1 < e.P * e.Q * sqSV R 0 ↔ 0 < 1
      rw [sv]
      exact iff_of_true (ht.trans_le (le_mul_of_one_le_right (by linarith)
        (by nlinarith only [h₀]))) Nat.zero_lt_one
    | succ j =>
      have m := NNReal.coe_le_coe.mpr (S.radOp.antitone_singularValue (Nat.succ_le_succ (Nat.zero_le j)))
      have t := pow_le_pow_left₀ (NNReal.coe_nonneg _) m 2
      change 1 < e.P * e.Q * sqSV R (j+1) ↔ j+1 < 1
      rw [sv]
      exact iff_of_false (not_lt.mpr ((mul_le_mul_of_nonneg_left (t.trans_eq h₁)
        (by linarith : 0 ≤ e.P*e.Q)).trans_eq h)) (by omega)
  · rintro ⟨d,B,T,D,⟨_,_,u',_,_,_,_,_,br,_,_,tr,toff,_⟩,count⟩
    have hd : d = c := center_unique_of_radialStrict (Frame.hu A) S.regU S.physU.2.1
      (center_of_radial u')
    subst d
    have bc : B = C := by
      ext1 k
      apply Lp.ext
      apply (withDensity_absolutelyContinuous _ _).ae_eq
      exact ((br k).and (row k)).mono fun _ h => h.1.2.trans h.2.2.symm
    subst B
    have he : T = R := by
      ext1 k
      let k' : Lp ℝ 2 (Thm2Spec.law (toBare e).Q V) := k
      let q := I ((I.toContinuousLinearMap†) k')
      have rad : RadAt c q := (hrad _).mpr ⟨_,rfl⟩
      have off : OffRad c (k'-q) := by
        intro f hf
        obtain ⟨g,rfl⟩ := (hrad _).mp hf
        rw [inner_sub_left,show ⟪q,I g⟫_ℝ = _ from I.inner_map_map _ _,
          ContinuousLinearMap.adjoint_inner_left]
        exact sub_eq_zero.mpr rfl
      have hz : T k - T q = 0 := (map_sub T k q).symm.trans (toff _ off)
      exact (sub_eq_zero.mp hz).trans ((tr q rad).1.trans (Frame.cLift A _))
    subst T
    have bound := not_lt.mp (mt (count 1).mp (lt_irrefl _))
    change e.P * e.Q * sqSV R 1 ≤ 1 at bound
    rw [hsecond] at bound
    exact moveMorse S (Frame.w A) (Frame.hu A) (Frame.hv A) bound

end Spectrum

section Orbit
open PureBare
open private unique_moduli from HlsLean.Foundations.PowerSharpnessAllOrders
open private transported pull_affine from HlsLean.Foundations.Theorem3iiStripCompletion

private theorem real_signs {e : BareExponents n} {F G f g : RF n}
    (ho : IsBareExtremal e F G) {u v : ℝ} (hu : u ∈ ({-1,1} : Set ℝ))
    (hv : v ∈ ({-1,1} : Set ℝ))
    (a : ∀ᵐ x, f x = u * F x) (b : ∀ᵐ x, g x = v * G x) : IsBareExtremalReal e f g := by
  have h : IsBareExtremalReal e F G := (real_and_complex_ext (e := toBare e) ho).1
  have sign : ∀ s ∈ ({-1, 1} : Set ℝ), ‖s‖ = 1 := by
    rintro s (rfl|rfl) <;> norm_num
  have val : swFunctional n e.α e.β e.γ f g = (u*v) * swFunctional n e.α e.β e.γ F G := by
    change (∫ x, ∫ y, f x * g y * swKernel n e.α e.β e.γ x y) =
      (u * v) * ∫ x, ∫ y, F x * G y * swKernel n e.α e.β e.γ x y
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [b] with y hy
    rw [hx,hy]
    ring
  refine ⟨(aemeasurable_const.mul h.1).congr (EventuallyEq.symm a),
    (aemeasurable_const.mul h.2.1).congr (EventuallyEq.symm b),?_,?_,?_⟩
  · exact (eLpNorm_congr_norm_ae (a.mono fun x hx => by rw [hx,norm_mul,sign u hu,one_mul])).trans h.2.2.1
  · exact (eLpNorm_congr_norm_ae (b.mono fun y hy => by rw [hy,norm_mul,sign v hv,one_mul])).trans h.2.2.2.1
  · rw [val,← ofReal_norm,norm_mul,norm_mul,sign u hu,sign v hv,one_mul,one_mul,ofReal_norm,h.2.2.2.2]

private theorem complex_phases {e : BareExponents n} {F G : RF n} {f g : CF n}
    (ho : IsBareExtremal e F G) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a : ∀ᵐ x, f x = u * F x) (b : ∀ᵐ x, g x = v * G x) : IsBareExtremalComplex e f g := by
  have h : IsBareExtremalComplex e (fun x => (F x : ℂ)) (fun y => (G y : ℂ)) :=
    (real_and_complex_ext (e := toBare e) ho).2
  have val : swFunctionalComplex e f g = (u*v) *
      swFunctionalComplex e (fun x => F x) (fun y => G y) := by
    unfold swFunctionalComplex
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,Measure.quasiMeasurePreserving_snd.ae b] with z hx hy
    simp only [prodC,hx,hy]
    ring
  refine ⟨(aemeasurable_const.mul h.1).congr (EventuallyEq.symm a),
    (aemeasurable_const.mul h.2.1).congr (EventuallyEq.symm b),?_,?_,?_⟩
  · exact (eLpNorm_congr_norm_ae (a.mono fun x hx => by rw [hx,norm_mul,hu,one_mul])).trans h.2.2.1
  · exact (eLpNorm_congr_norm_ae (b.mono fun y hy => by rw [hy,norm_mul,hv,one_mul])).trans h.2.2.2.1
  · rw [val,← ofReal_norm,norm_mul,norm_mul,hu,hv,one_mul,one_mul,ofReal_norm,h.2.2.2.2]

private lemma recover {x p m : ℝ} (hx : 0 ≤ x) (hp : 1 < p) (hm : 0 < m) :
    let P := 1/(p-1)
    x = m^(-(1/p)) * (m^(1/(P+1)) * x^(p-1))^P := by
  intro P
  have h := sub_pos.mpr hp
  have a : (p-1)*P = 1 := mul_one_div_cancel h.ne'
  have b : 1/(P+1)*P = 1/p := by
    rw [one_div,inv_mul_eq_div]
    exact (div_eq_div_iff (by unfold P; positivity) (zero_lt_one.trans hp).ne').mpr (by
      linear_combination a)
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hm _).le (Real.rpow_nonneg hx _),← Real.rpow_mul hx,a,
    Real.rpow_one,← Real.rpow_mul hm.le,b,← mul_assoc,← Real.rpow_add hm,neg_add_cancel,Real.rpow_zero,one_mul]

private theorem from_orbit {e : BareExponents n} {F G U V : RF n}
    (h : IsBareExtremal e F G) (hor : SamePotentialOrbit e (potL e F) (potR e G) U V) :
    FromOpt e U V := by
  obtain ⟨ρ,c,p,w,a,b⟩ := hor
  let f : RF n := fun x => ρ ^ ((n:ℝ)/e.p) * F (ρ • (x-c))
  let g : RF n := fun x => ρ ^ ((n:ℝ)/e.q) * G (ρ • (x-c))
  have o : SameNormalizedOrbit e F G f g := ⟨ρ,c,p,w,.of_forall fun _ => rfl,.of_forall fun _ => rfl⟩
  refine ⟨f,g,transported (e := toBare e) (F₀ := F) (G₀ := G) (W := f) (Z := g) h o,?_,?_⟩
  · filter_upwards [a,pull_affine p c h.2.2.1] with x hx hp
    have he : (n:ℝ)/e.p * (e.p-1) = e.a := by rw [e.a_eq]; field_simp [e.p_pos.ne']
    simp only [hx,potL,f]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos p _).le hp,
      ← Real.rpow_mul p.le,he,mul_left_comm]
  · filter_upwards [b,pull_affine p c h.2.2.2.1] with x hx hp
    have he : (n:ℝ)/e.q * (e.q-1) = e.b := by rw [e.b_eq]; field_simp [e.q_pos.ne']
    simp only [hx,potR,g]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos p _).le hp,
      ← Real.rpow_mul p.le,he,mul_left_comm]

private lemma from_test {e : BareExponents n} {U V : RF n} (h : FromOpt e U V) :
    IsBarePotentialSystem e U V ∧ RadialMorseTest e U V := by
  obtain ⟨F,G,h,a,b⟩ := h
  have s := (Thm2Spec.bare_optimizer_potentials (toBare e) F G h).2.1
  have m := Thm2Spec.bare_optimizer_morse (toBare e) F G h
  refine ⟨(Bare.isBarePotentialSystem_iff_global_solves (toBare e) U V).mpr
    (BareBridge.solves_congr_ae _ (u := (potL e F,potR e G)) (v := (U,V))
      ((Bare.isBarePotentialSystem_iff_global_solves (toBare e) _ _).mp s) a.symm b.symm),?_⟩
  apply morse_of_orbit (toBare e) s m
  refine ⟨1,0,one_pos,fun _ => rfl,?_,?_⟩
  · simp only [sub_zero,one_smul,Real.one_rpow,one_mul]; exact a
  · simp only [sub_zero,one_smul,Real.one_rpow,one_mul]; exact b

private lemma anchored {e : BareExponents n} {F G : RF n} (opt : IsBareExtremal e F G)
    (rad : ∀ x y, ‖x‖ = ‖y‖ → F x = F y ∧ G x = G y) :
    IsCenteredNormalization e (potL e F) (potR e G) F G := by
  have h := Thm2Spec.bare_optimizer_potentials (toBare e) F G opt
  have m : (∫ x, potL e F x ^ (e.P+1)) = sharpEnergy e := h.2.2.1
  refine ⟨fun x y hy => ?_,?_⟩
  · simp only [potL,potR,(rad x y hy).1,(rad x y hy).2,and_self]
  · filter_upwards [opt.2.2.1,opt.2.2.2.1] with x hx hy
    rw [m]
    exact ⟨recover hx e.hp h.1,recover hy e.hq h.1⟩

/-- One choice of representative works for all three scalar classes. The
radial Morse condition can equivalently be imposed by counting the
approximation numbers of the physical operator, with strict threshold. -/
theorem pure_theorem_1_exact_biimplication (e : BareExponents n) :
    UniqueOrbit e ∧
    ∃ F G : RF n, IsBareExtremal e F G ∧
      IsCenteredNormalization e (potL e F) (potR e G) F G ∧
      (∀ f g, IsBareExtremal e f g ↔ SameNormalizedOrbit e F G f g) ∧
      (∀ f g, IsBareExtremalReal e f g ↔ SameRealOrbit e F G f g) ∧
      (∀ f g, IsBareExtremalComplex e f g ↔
        SameComplexOrbit e (fun x => (F x : ℂ)) (fun y => (G y : ℂ)) f g) ∧
      (∀ u v, FromOpt e u v ↔ SamePotentialOrbit e (potL e F) (potR e G) u v) ∧
      (∀ u v, FromOpt e u v ↔ IsBarePotentialSystem e u v ∧ HasIndex e u v 1) := by
  let d := toBare e
  let Z := Unconditional.optimizerOfFields d.toGlobal (Thm6IFT.profile d)
  let F : RF n := Z.1
  let G : RF n := Z.2
  have opt : IsBareExtremal e F G := (Thm6IFT.profile_physical d).2.1
  have center := anchored opt (by
    intro x y he
    simp only [F,G,Z,Unconditional.optimizerOfFields,Unconditional.physicalPairOfFields,he,and_self])
  have orbit (f g) : IsBareExtremal e f g ↔ SameNormalizedOrbit e F G f g :=
    ⟨fun h => unique_moduli d F G f g opt h,
      fun h => transported (e := d) (F₀ := F) (G₀ := G) (W := f) (Z := g) opt h⟩
  have o := from_test (e := e) (U := potL e F) (V := potR e G) ⟨F,G,opt,.rfl,.rfl⟩
  obtain ⟨U,V,_,_,_,_,_,_,cls,_⟩ := HighOrderGlobal.bare_theorem_1_all_orders d
  have same (u v) (s : IsBarePotentialSystem e u v) (t : RadialMorseTest e u v) :
      SamePotentialOrbit e (potL e F) (potR e G) u v := by
    have k := (Bare.samePotentialOrbit_iff_global_orbit d U V _ _).mp (cls _ _ o.1 o.2)
    have l := (Bare.samePotentialOrbit_iff_global_orbit d U V _ _).mp (cls u v s t)
    exact (Bare.samePotentialOrbit_iff_global_orbit d _ _ u v).mpr
      (BareBridge.orbit_trans _ (BareBridge.orbit_symm _ k) l)
  have po (u v) : FromOpt e u v ↔ SamePotentialOrbit e (potL e F) (potR e G) u v :=
    ⟨fun h => same _ _ (from_test h).1 (from_test h).2,from_orbit opt⟩
  have ii (u v) : FromOpt e u v ↔ IsBarePotentialSystem e u v ∧ HasIndex e u v 1 :=
    ⟨fun h => ⟨(from_test h).1,(physical_index (from_test h).1).mp (from_test h).2⟩,
     fun h => (po u v).mpr (same u v h.1 ((physical_index h.1).mpr h.2))⟩
  refine ⟨⟨_,_,F,G,o.1,opt,center,o.2,.rfl,.rfl,orbit,po,ii⟩,F,G,opt,center,orbit,?_,?_,po,ii⟩
  · intro f g
    constructor
    · intro h
      obtain ⟨he,s,t,hs,ht,hf,hg⟩ :=
        ComplexExt.real_extremal_sign_rigidity d (f := f) (g := g) h
      obtain ⟨ρ,c,hρ,hc,a,b⟩ := (orbit _ _).mp he
      refine ⟨s,t,ρ,c,hs,ht,hρ,hc,?_,?_⟩
      · filter_upwards [hf,a] with x hx hy
        exact hx.trans ((congrArg (s * ·) hy).trans (mul_assoc _ _ _).symm)
      · filter_upwards [hg,b] with x hx hy
        exact hx.trans ((congrArg (t * ·) hy).trans (mul_assoc _ _ _).symm)
    · rintro ⟨s,t,ρ,c,hs,ht,hρ,hc,a,b⟩
      have k := (orbit (fun x => ρ ^ ((n:ℝ)/e.p) * F (ρ • (x-c)))
        (fun x => ρ ^ ((n:ℝ)/e.q) * G (ρ • (x-c)))).mpr
        ⟨ρ,c,hρ,hc,.of_forall fun _ => rfl,.of_forall fun _ => rfl⟩
      exact real_signs k hs ht (a.mono fun _ h => h.trans (mul_assoc ..))
        (b.mono fun _ h => h.trans (mul_assoc ..))
  · intro f g
    constructor
    · intro h
      obtain ⟨he,s,t,hs,ht,hf,hg⟩ :=
        ComplexExt.complex_extremal_phase_rigidity d (f := f) (g := g) h
      obtain ⟨ρ,c,hρ,hc,a,b⟩ := (orbit _ _).mp he
      refine ⟨s,t,ρ,c,hs,ht,hρ,hc,?_,?_⟩
      · filter_upwards [hf,a] with x hx hy
        exact hx.trans (by rw [hy,Complex.ofReal_mul,mul_assoc])
      · filter_upwards [hg,b] with x hx hy
        exact hx.trans (by rw [hy,Complex.ofReal_mul,mul_assoc])
    · rintro ⟨s,t,ρ,c,hs,ht,hρ,hc,a,b⟩
      have k := (orbit (fun x => ρ ^ ((n:ℝ)/e.p) * F (ρ • (x-c)))
        (fun x => ρ ^ ((n:ℝ)/e.q) * G (ρ • (x-c)))).mpr
        ⟨ρ,c,hρ,hc,.of_forall fun _ => rfl,.of_forall fun _ => rfl⟩
      exact complex_phases k hs ht (a.mono fun _ h => by rw [h,Complex.ofReal_mul,mul_assoc])
        (b.mono fun _ h => by rw [h,Complex.ofReal_mul,mul_assoc])

end Orbit

/-! ### A fixed chart through moving resonances

Only the implication from a slow rate to a marked end is stable under
perturbation. At a redundant mark we tilt the incoming power by a little
less than the outgoing rate, retaining integrability of both kernels. -/

section FixedChart
open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
open Thm6IFT Thm6IFT.Scale
open scoped BoundedContinuousFunction
open Real (exp)
open MovingPlanes (sphericalLag)
open private weighted_sandwich from HlsLean.Foundations.TailsAndChart
open private pen return_rate decay_int from HlsLean.Foundations.ChartEstimates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V} {ε : ℝ}
    {a b m l ξ q ζ : V → ℝ} {w z : V → C(EReal,ℝ)} {p : Marks} {i : Bool} {u : Space n}
    {k : ℕ∞ω}

private structure nearData (x : V) (u : Space n) (p : Marks) (i : Bool)
    (l a b m ξ : V → ℝ) (w z : V → C(EReal,ℝ)) : Prop where
  unit : ‖u‖ = 1
  angular : AnalyticAt ℝ l x
  left : AnalyticAt ℝ a x
  right : AnalyticAt ℝ b x
  degree : AnalyticAt ℝ m x
  extra : AnalyticAt ℝ ξ x
  out : AnalyticAt ℝ w x
  src : AnalyticAt ℝ z x
  lower : ∃ δ > 0, ∀ᶠ y in 𝓝 x, ∀ t : ℝ, δ ≤ w y t ∧ δ ≤ z y t
  pos : 0 < a x ∧ 0 < b x ∧ 0 < m x ∧ 0 < l x ∧ l x < n
  markL : m x*b x ≤ a x → p true = some i
  markR : m x*a x ≤ b x → p false = some i
  sum : ∀ y, a y + b y = l y

private def dropRate (a b m ε : ℝ) := if m*b < a then 0 else m*b-a+ε

private def nearRate (x : V) (ε : ℝ) (a b m : V → ℝ) (y : V) :=
  m y * b y - dropRate (a x) (b x) (m x) ε

private theorem dropNN {a b m : ℝ} (he : 0 < ε) : 0 ≤ dropRate a b m ε := by
  unfold dropRate
  split
  · exact le_rfl
  · rename_i H
    exact add_nonneg (sub_nonneg.mpr (le_of_not_gt H)) he.le

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem nearGap_pos (a b m : V → ℝ) (x : V) (he : 0 < ε) : 0 < a x - nearRate x ε a b m x := by
  unfold nearRate dropRate
  split <;> linarith

private theorem nearRate_analytic (ε : ℝ) (_ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hm : AnalyticAt ℝ m x) : AnalyticAt ℝ (nearRate x ε a b m) x := by
  exact (hm.mul hb).sub analyticAt_const

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem nearRate_zero (x : V) (a b m : V → ℝ) :
    nearRate x 0 a b m x = min (a x) (m x * b x) := by
  unfold nearRate dropRate
  split
  · rename_i h
    rw [sub_zero,min_eq_right h.le]
  · rename_i h
    rw [min_eq_left (le_of_not_gt h)]
    ring

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem nearRate_tendsto (x : V) (a b m : V → ℝ) :
    Tendsto (fun ε => nearRate x ε a b m x) (𝓝 0) (𝓝 (min (a x) (m x*b x))) := by
  rw [← nearRate_zero]
  change ContinuousAt (fun ε => nearRate x ε a b m x) 0
  unfold nearRate dropRate
  split_ifs <;> fun_prop

private theorem nearRatio_half (j : Bool) (he : 0 < ε)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hm : AnalyticAt ℝ m x) :
    Family ω x (fun y t =>
      exp (-(a y-nearRate x ε a b m y) * max (if j then -t else t) 0)) := by
  exact Family.half (ha.sub (nearRate_analytic ε ha hb hm)) (nearGap_pos a b m x he) j

private theorem nearRatio (he : 0 < ε)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hm : AnalyticAt ℝ m x) :
    Family ω x (fun y t => weight (a y - nearRate x ε a b m y)
      (b y - nearRate x ε b a m y) t) := by
  apply ((nearRatio_half true he ha hb hm).mul (nearRatio_half false he hb ha hm)).congr
  refine .of_forall fun y t => ?_
  simp only [weight,ite_true,Bool.false_eq_true,ite_false,← Real.exp_add,sub_eq_add_neg,neg_mul]

private def nearScaled (x : V) (ε : ℝ) (u : Space n) (p : Marks) (i : Bool) (l a b m ξ : V → ℝ)
    (w z : V → C(EReal,ℝ)) (y : V) (t : ℝ) :=
  weight (-(nearRate x ε a b m y)) (-(nearRate x ε b a m y)) t * raw u p i l a b m ξ w z y t

private def nearSafe (x : V) (a b m : V → ℝ) (ε : ℝ) :=
  0 < ε ∧ 0 < nearRate x ε a b m x ∧ 0 < nearRate x ε b a m x

variable (D : nearData x u p i l a b m ξ w z)

include D in
private theorem nearTerm (he : nearSafe x a b m ε) (j : Bool) :
    Family ω x (fun y t => weight (-nearRate x ε a b m y) (-nearRate x ε b a m y) t *
      (χ p i j t * conv (sphericalLag (l y) (a y) (b y) u)
        (raised p i j (a y) (b y) (m y) (z y)) t)) := by
  by_cases h : p j = some i
  · let A := nearRate x ε a b m
    let B := nearRate x ε b a m
    have hA := nearRate_analytic ε D.left D.right D.degree
    have hB := nearRate_analytic ε D.right D.left D.degree
    obtain ⟨ha,hb,_,hl,hn⟩ := D.pos
    obtain ⟨δ,hd,hz⟩ := D.lower
    have hv := hz.mono fun y hy (t : ℝ) => (hy t).2
    simp_rw [tilted_out,tilt_lag]
    apply (Family.cutoff p i j).mul
    cases j
    · have hs : 0 < b x - B x := nearGap_pos b a m x he.1
      have ht := raised_analytic (a := a) (b := b) (j := false)
        hd D.src hv D.degree (dropNN (a := b x) (b := a x) (m := m x) he.1) p i
      have hr := ht.lag D.unit D.angular (D.left.add hB) (D.right.sub hB)
        hl hn (add_pos ha he.2.2) hs
      simpa only [Pi.add_apply,Pi.sub_apply,nearRate,ite_true,Bool.false_eq_true,ite_false] using hr
    · have hs : 0 < a x + -A x := by
        rw [← sub_eq_add_neg]; exact nearGap_pos a b m x he.1
      have ht := raised_analytic (a := a) (b := b) (j := true)
        hd D.src hv D.degree (dropNN (a := a x) (b := b x) (m := m x) he.1) p i
      have hr := ht.lag D.unit D.angular (D.left.add hA.neg) (D.right.sub hA.neg)
        hl hn hs (by change 0 < b x - -A x; rw [sub_neg_eq_add]; exact add_pos hb he.2.1)
      simpa only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,nearRate,ite_true] using hr
  · simp only [χ,ite_eq_right h,zero_mul,mul_zero]
    exact Family.zero

include D in
private theorem nearReconstruct (he : nearSafe x a b m ε) :
    Family ω x (nearScaled x ε u p i l a b m ξ w z) := by
  have hb := (nearRatio he.1 D.left D.right D.degree).mul (Family.chart D.out.contDiffAt)
  apply (hb.add ((Family.factor D.extra.contDiffAt).mul
    ((nearTerm D he true).add (nearTerm D he false)))).congr
  refine .of_forall fun y t => ?_
  unfold nearScaled raw rowRecon raised
  dsimp only
  rw [mul_add (weight _ _ t),mul_left_comm _ (exp _),mul_add (weight _ _ t),
    ← mul_assoc _ (weight (a y) (b y) t),weight_mul,neg_add_eq_sub,neg_add_eq_sub]

private theorem nearRate_alternative (he : 0 < ε) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hm : AnalyticAt ℝ m x) :
    ∀ᶠ y in 𝓝 x, nearRate x ε a b m x = min (a x) (m x*b x) ∨
      a y - nearRate x ε a b m y ≤ 2*ε := by
  by_cases h : nearRate x ε a b m x = min (a x) (m x*b x)
  · exact .of_forall fun _ => .inl h
  have hu : a x - nearRate x ε a b m x < 2*ε := by
    by_cases h' : m x*b x < a x
    · exact (h (by simp [nearRate,dropRate,h',min_eq_right h'.le])).elim
    · simp only [nearRate,dropRate,ite_eq_right h']
      linarith
  exact ((ha.continuousAt.sub (nearRate_analytic ε ha hb hm).continuousAt).eventually
    (gt_mem_nhds hu)).mono fun _ hy => Or.inr hy.le

include D in
private theorem nearBaseline (ε : ℝ) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 x, ∀ t, δ *
      weight (a y-nearRate x ε a b m y) (b y-nearRate x ε b a m y) t ≤
        nearScaled x ε u p i l a b m ξ w z y t := by
  obtain ⟨δ,hd,hz⟩ := D.lower
  obtain ⟨ha,hb,hm,hl,hn⟩ := D.pos
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [hz,D.left.continuousAt.eventually (lt_mem_nhds ha),
    D.right.continuousAt.eventually (lt_mem_nhds hb),D.degree.continuousAt.eventually
      (lt_mem_nhds hm),D.angular.continuousAt.eventually (lt_mem_nhds hl),
    D.angular.continuousAt.eventually (gt_mem_nhds hn)] with y hy hy₁ hy₂ hy₃ hy₄ hy₅ t
  have hlo (s : EReal) : δ/2 < z y s := by
    apply (half_lt_self hd).trans_le
    induction s using EReal.rec with
    | coe t => exact (hy t).2
    | bot => exact ge_of_tendsto ((z y).continuous.tendsto _ |>.comp EReal.tendsto_coe_atBot)
                (.of_forall fun s => (hy s).2)
    | top => exact ge_of_tendsto ((z y).continuous.tendsto _ |>.comp EReal.tendsto_coe_atTop)
                (.of_forall fun s => (hy s).2)
  have h0 : weight (a y) (b y) t * w y t ≤ raw u p i l a b m ξ w z y t :=
    (weighted_sandwich (a := p) (i := i) hy₂ hy₁ hy₃
      (spherical_subcritical D.unit hy₄ hy₅ hy₁ hy₂)
      (ae_of_all _ (MovingPlanes.sphericalLag_nonneg _ _ _ _)) (half_pos hd) hlo
      (fun s => Real.exp_pos (ξ y * ψ s)) t).1
  unfold nearScaled
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
  rw [← mul_assoc,weight_mul,neg_add_eq_sub,neg_add_eq_sub,mul_comm (δ/2)]
  exact mul_le_mul_of_nonneg_left ((half_lt_self hd).le.trans (hy t).1) (Real.exp_pos _).le

include D in
private theorem nearScaled_lower (he : nearSafe x a b m ε) (h : Floor x a b m (raw u p i l a b m ξ w z)) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ∀ t, κ * exp (-(2*ε)*|t|) ≤ nearScaled x ε u p i l a b m ξ w z y t := by
  obtain ⟨c,hc,hf⟩ := h
  obtain ⟨δ,hd,hb⟩ := nearBaseline D ε
  obtain ⟨F,hF,hF'⟩ := nearReconstruct D he
  let κ := min δ (c/2)
  have hk : 0 < κ := lt_min hd (half_pos hc)
  refine ⟨κ,hk,?_⟩
  filter_upwards [hb,nearRate_alternative he.1 D.left D.right D.degree,
    nearRate_alternative he.1 D.right D.left D.degree,hF',
    hF.continuousAt.eventually (Metric.ball_mem_nhds (F x) (half_pos hc))]
    with y hy hL hR heq hr t
  have hsmall : κ * exp (-(2*ε)*|t|) ≤ κ := mul_le_of_le_one_right hk.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg zero_le_two he.1.le)) (abs_nonneg _)))
  have hbig (h : weight (-nearRate x ε a b m x) (-nearRate x ε b a m x) t *
      weight (min (a x) (m x*b x)) (min (b x) (m x*a x)) t = 1) :
      κ ≤ nearScaled x ε u p i l a b m ξ w z y t := by
    have h₀ : c ≤ F x t := by
      rw [hF'.self_of_nhds,nearScaled]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf t) (Real.exp_pos _).le)
      rw [mul_left_comm,h,mul_one]
    rw [← heq]
    rw [dist_eq_norm] at hr
    have hu : |F y t - F x t| < c / 2 := ((F y - F x).norm_coe_le_norm t).trans_lt hr
    exact (min_le_right _ _).trans (by linarith [(abs_lt.mp hu).1])
  have hbase (h : -(2*ε)*|t| ≤
      -(a y-nearRate x ε a b m y)*max (-t) 0 - (b y-nearRate x ε b a m y)*max t 0) :=
    (mul_le_mul (show κ ≤ δ from min_le_left _ _) (Real.exp_le_exp.mpr h)
      (Real.exp_pos _).le hd.le).trans (hy t)
  rcases le_total t 0 with ht|ht
  · rcases hL with he|he
    · apply hsmall.trans
      apply hbig
      rw [weight_mul,he,neg_add_cancel,weight,max_eq_right ht]
      simp
    · apply hbase
      rw [abs_of_nonpos ht,max_eq_left (neg_nonneg.mpr ht),max_eq_right ht,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (neg_le_neg he) (neg_nonneg.mpr ht)
  · rcases hR with he|he
    · apply hsmall.trans
      apply hbig
      rw [weight_mul,he,neg_add_cancel,weight,max_eq_right (neg_nonpos.mpr ht)]
      simp
    · apply hbase
      rw [abs_of_nonneg ht,max_eq_left ht,max_eq_right (neg_nonpos.mpr ht),mul_zero,zero_sub,
        ← neg_mul (b y - nearRate x ε b a m y)]
      exact mul_le_mul_of_nonneg_right (neg_le_neg he) ht

include D in
private theorem nearPowered {k : ℕ∞ω} (hk : Orders k) (hω : k ≠ ω)
    (h : Floor x a b m (raw u p i l a b m ξ w z)) {q c d : V → ℝ}
    (hq : AnalyticAt ℝ q x) (hc : AnalyticAt ℝ c x) (hd : AnalyticAt ℝ d x) (hp : 0 < q x)
    (h₁ : 0 < c x + q x * min (a x) (m x*b x))
    (h₂ : 0 < d x + q x * min (b x) (m x*a x)) :
    Family k x (fun y t => weight (c y) (d y) t * raw u p i l a b m ξ w z y t ^ q y) := by
  have hnear : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < nearRate x ε a b m x ∧ 0 < nearRate x ε b a m x ∧
      0 < c x + q x * nearRate x ε a b m x - cost k*(2*ε) ∧
      0 < d x + q x * nearRate x ε b a m x - cost k*(2*ε) := by
    obtain ⟨ha,hb,hm,_⟩ := D.pos
    have hl := nearRate_tendsto x a b m
    have hr := nearRate_tendsto x b a m
    have H := ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul 2).const_mul (cost k)
    simp only [mul_zero] at H
    exact (hl.eventually (lt_mem_nhds (lt_min ha (mul_pos hm hb)))).and
      ((hr.eventually (lt_mem_nhds (lt_min hb (mul_pos hm ha)))).and
        ((((hl.const_mul (q x)).const_add (c x)).sub H).eventually
          (lt_mem_nhds (by simpa using h₁)) |>.and
         ((((hr.const_mul (q x)).const_add (d x)).sub H).eventually
          (lt_mem_nhds (by simpa using h₂)))))
  obtain ⟨ε,he,ha,hb,hl,hr⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hpos : 0 < ε := he
  have hs : nearSafe x a b m ε := ⟨hpos,ha,hb⟩
  obtain ⟨κ,hκ,hf⟩ := nearScaled_lower D hs h
  let r := cost k * (2*ε)
  have hu := damped hk (nearReconstruct D hs) hq hp hpos.le (fun h => (hω h).elim) (fun h => (hpos.ne' h).elim) hκ hf
  have hA : AnalyticAt ℝ (fun y => c y + q y * nearRate x ε a b m y - r) x :=
    (hc.add (hq.mul (nearRate_analytic ε D.left D.right D.degree))).sub analyticAt_const
  have hB : AnalyticAt ℝ (fun y => d y + q y * nearRate x ε b a m y - r) x :=
    (hd.add (hq.mul (nearRate_analytic ε D.right D.left D.degree))).sub analyticAt_const
  apply ((Family.decay hA hB hl hr).mul hu).congr
  filter_upwards [hf] with y hy t
  have ht := (mul_pos hκ (Real.exp_pos _)).trans_le (hy t)
  have hv : 0 < raw u p i l a b m ξ w z y t := pos_of_mul_pos_right ht (Real.exp_pos _).le
  rw [nearScaled,weight_power _ _ _ _ _ hv,← weight_same r t,← mul_assoc,weight_mul,
    ← mul_assoc,weight_mul]
  congr 2 <;> ring

private theorem nearMargin {a b m q l : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hq : 0 < q) (hp : 1 < q*m) (hs : a+b=l) (p : Marks) (i j : Bool)
    (he : m*b ≤ a → p j = some i) :
    0 < pen p i j l - a + m * min b (q*a) := by
  by_cases h : p j = some i
  · rw [pen,ite_eq_left h,← hs,add_sub_cancel_left]
    exact add_pos hb (mul_pos hm (lt_min hb (mul_pos hq ha)))
  · rw [pen,ite_eq_right h]
    linarith [return_rate ha hm hp (not_le.mp (mt he h))]

private theorem nearRow (D : nearData x u p i l a b m ξ w z) (J : nearData x u p (!i) l b a q ζ z w)
    (hk : Orders k) (hω : k ≠ ω) (hp : 1 < q x*m x)
    (h : Floor x b a q (raw u p (!i) l b a q ζ z w)) :
    ∃ g : V → C(EReal,ℝ), ContDiffAt ℝ k g x ∧
      ∀ᶠ y in 𝓝 x, ∀ t : ℝ, weight (a y) (b y) t * g y t =
        reduced p i (MovingPlanes.sphericalLag (l y) (a y) (b y) u)
          (power (m y) (raw u p (!i) l b a q ζ z w y)) t := by
  obtain ⟨ha,hb,hm,hl,hn⟩ := D.pos
  have hq := J.pos.2.2.1
  have hs := nearMargin ha hb hm hq hp (D.sum x) p i true D.markL
  have ht := nearMargin hb ha hm hq hp (J.sum x) p i false D.markR
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs ht)
  have hu := nearPowered J hk hω h (c := fun _ => 0) (d := fun _ => 0) D.degree
    analyticAt_const analyticAt_const hm
    (by simpa using mul_pos hm (lt_min hb (mul_pos hq ha)))
    (by simpa using mul_pos hm (lt_min ha (mul_pos hq hb)))
  have hf : Family k x (fun y => power (m y) (raw u p (!i) l b a q ζ z w y)) := by
    apply hu.congr
    exact .of_forall fun y t => by simp [weight,power]
  refine Bridge.normalized_row D.unit p i D.angular hl hn D.left.continuousAt
    D.right.continuousAt ha hb D.sum hr hf ?_
  apply nearPowered J hk hω h D.degree
    (((pen_analytic p i true D.angular).sub D.left).sub analyticAt_const)
    (((pen_analytic p i false D.angular).sub D.right).sub analyticAt_const) hm
  · simp only [Pi.sub_apply]; linarith [(lt_min_iff.mp hr').1]
  · simp only [Pi.sub_apply]; linarith [(lt_min_iff.mp hr').2]

private theorem nearMoment (D : nearData x u p i l a b m ξ w z) (hk : Orders k)
    (hω : k ≠ ω) (hq : AnalyticAt ℝ q x) (hp : 0 < q x)
    (h : Floor x a b m (raw u p i l a b m ξ w z)) :
    ContDiffAt ℝ k (fun y => ∫ t, raw u p i l a b m ξ w z y t ^ q y) x ∧
    ContDiffAt ℝ k (fun y => ∫ t, Real.sign t * raw u p i l a b m ξ w z y t ^ q y) x := by
  obtain ⟨ha,hb,hm,_⟩ := D.pos
  obtain ⟨r,hr,hu⟩ := exists_between (lt_min (mul_pos hp (lt_min ha (mul_pos hm hb)))
    (mul_pos hp (lt_min hb (mul_pos hm ha))))
  let g := fun y t => weight (-r) (-r) t * raw u p i l a b m ξ w z y t ^ q y
  have hg : Family k x g := nearPowered D hk hω h hq analyticAt_const analyticAt_const hp
    (by linarith [(lt_min_iff.mp hu).1]) (by linarith [(lt_min_iff.mp hu).2])
  have eq (y t) : Real.exp (-r*|t|) * g y t = raw u p i l a b m ξ w z y t ^ q y := by
    rw [← weight_same]
    unfold g
    rw [← mul_assoc,weight_mul]
    simp [weight]
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hi := (decay_int hr).mul_bdd hs.aestronglyMeasurable
    (c := 1) (ae_of_all _ fun t => by unfold Real.sign; split_ifs <;> norm_num)
  constructor
  · simpa only [eq] using average_smooth (decay_int hr) hg
  · have hh := average_smooth hi hg
    apply hh.congr_of_eventuallyEq
    refine .of_forall fun y => integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [mul_comm (Real.exp _),mul_assoc,eq]


open private weight_bound bounded_remainder from HlsLean.Foundations.TailsAndChart

/- A positive piece of the tilted convolution gives the missing slow lower
bound. No asymptotics of the neighbouring, generally non-optimal point are
assumed. -/
private lemma slow_piece {a b m l δ : ℝ} {z : C(EReal,ℝ)} {j : Bool}
    (hu : ‖u‖ = 1) (hl : 0 < l) (hn : l < n) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (hd : 0 < δ) (hz : ∀ t : ℝ, δ ≤ z t) (hj : p j = some i)
    (hs : if j then m*b < a else m*a < b) :
    ∃ c > 0, ∀ t : ℝ, 2 ≤ (if j then -t else t) →
      c * weight (m*b) (m*a) t ≤
        χ p i j t * conv (sphericalLag l a b u) (raised p i j a b m z) t := by
  let d := if j then -(m*b) else m*a
  let G := sphericalLag l (a+d) (b-d) u
  have hG : Integrable G := by
    apply spherical_subcritical hu hl hn <;>
      cases j <;> simp only [d, Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;>
      nlinarith [mul_pos hm ha,mul_pos hm hb]
  have hnn (r) : 0 ≤ G r := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  let S := Icc (0:ℝ) 1
  have hp : 0 < ∫ r in S, G r := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn) hG.integrableOn).mpr
    refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (show (0:ℝ) < 1 from zero_lt_one)))
      (measure_mono fun r hr => ⟨?_,hr.1.le,hr.2.le⟩)
    have hdim : 0 < n := by exact_mod_cast hl.trans hn
    exact (Unconditional.sphericalLag_pos_of_ne hdim hu hl hr.1.ne').ne'
  let f : ℝ → ℝ := fun r => χ p i j r * (z r)^m
  have hz' (r : ℝ) := hd.trans_le (hz r)
  have fnn (r : ℝ) : 0 ≤ f r :=
    mul_nonneg (χ_bounds _ _ _ _).1 (Real.rpow_pos_of_pos (hz' r) _).le
  have hc : Continuous f := (χ_cont _ _ _).mul
    ((z.continuous.comp continuous_coe_real_ereal).rpow_const fun r => Or.inl (hz' r).ne')
  have hb' (r) : ‖f r‖ ≤ ‖z‖^m := by
    rw [Real.norm_of_nonneg (fnn _)]
    exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos (hz' r) _).le (χ_bounds _ _ _ _).2).trans
      (Real.rpow_le_rpow (hz' r).le ((le_abs_self _).trans (z.norm_coe_le_norm r)) hm.le)
  have htilt : tilt d (raised p i j a b m z) = f := by
    funext r
    simpa only [d,sub_zero,neg_zero,zero_mul,Real.exp_zero,one_mul,f] using
      tilted_input p i j a b m 0 z (fun r => (hz' r).le) r
  refine ⟨(∫ r in S, G r) * δ^m, mul_pos hp (Real.rpow_pos_of_pos hd _),fun t ht => ?_⟩
  have cut (s : ℝ) (h : 1 ≤ if j then -s else s) : χ p i j s = 1 := by
    rw [χ,ite_eq_left hj,Real.smoothTransition.one_of_one_le h]
  apply le_of_mul_le_mul_left _ (show 0 < weight (-(m*b)) (-(m*a)) t from Real.exp_pos _)
  rw [mul_left_comm,weight_mul,neg_add_cancel,neg_add_cancel,
    show weight 0 0 t = 1 by simp [weight],mul_one,tilted_out,cut t (by linarith),one_mul,
    htilt,tilt_lag]
  change (∫ r in S, G r) * δ^m ≤ ∫ r, G r * f (t-r)
  rw [← integral_mul_const]
  have hi := bounded_remainder hG hc hb' t
  refine (setIntegral_mono_on (hG.mul_const _).integrableOn hi.integrableOn
    measurableSet_Icc ?_).trans
    (setIntegral_le_integral hi (ae_of_all _ fun r => mul_nonneg (hnn r) (fnn _)))
  intro r hr
  have he : 1 ≤ if j then -(t-r) else t-r := by
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ht ⊢ <;>
      linarith [hr.1,hr.2]
  apply mul_le_mul_of_nonneg_left _ (hnn r)
  unfold f
  rw [cut _ he,one_mul]
  exact Real.rpow_le_rpow hd.le (hz _) hm.le

include D in
private theorem nearFloor : Floor x a b m (raw u p i l a b m ξ w z) := by
  obtain ⟨ha,hb,hm,hl,hn⟩ := D.pos
  obtain ⟨δ,hd,hlo⟩ := D.lower
  have hz := fun t => (hlo.self_of_nhds t).2
  have hw := fun t => (hlo.self_of_nhds t).1
  let G := sphericalLag (l x) (a x) (b x) u
  let r := min (a x) (m x*b x)
  let s := min (b x) (m x*a x)
  let F := fun j t => χ p i j t * conv G (raised p i j (a x) (b x) (m x) (z x)) t
  have nn (j t) : 0 ≤ F j t :=
    mul_nonneg (χ_bounds _ _ _ _).1 (integral_nonneg fun y =>
      mul_nonneg (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
        (mul_nonneg (χ_bounds _ _ _ _).1 (Real.rpow_pos_of_pos
          (mul_pos (Real.exp_pos _) (hd.trans_le (hz _))) _).le))
  have slow (j : Bool) : ∃ c > 0, ∀ t : ℝ, 2 ≤ (if j then -t else t) →
      (if j then m x*b x < a x else m x*a x < b x) →
      c * weight (m x*b x) (m x*a x) t ≤ F j t := by
    by_cases h : if j then m x*b x < a x else m x*a x < b x
    · have hj : p j = some i := by
        cases j
        · exact D.markR (le_of_lt (show m x*a x < b x from h))
        · exact D.markL (le_of_lt (show m x*b x < a x from h))
      obtain ⟨c,hc,he⟩ := slow_piece D.unit hl hn ha hb hm hd hz hj h
      exact ⟨c,hc,fun t ht _ => he t ht⟩
    exact ⟨1,one_pos,fun _ _ hs => (h hs).elim⟩
  obtain ⟨c,hc,hL⟩ := slow true
  obtain ⟨d,hd',hR⟩ := slow false
  let E := exp (-|ξ x|)
  let W := exp (-(a x+b x)*2)
  let κ := min (W*δ) (E*min c d)
  have hp : 0 < κ := lt_min (mul_pos (Real.exp_pos _) hd) (mul_pos (Real.exp_pos _) (lt_min hc hd'))
  refine ⟨κ,hp,fun t => ?_⟩
  change κ * weight r s t ≤ weight (a x) (b x) t * w x t +
    exp (ξ x * ψ t) * (F true t + F false t)
  have hb₀ := le_add_of_nonneg_right (a := weight (a x) (b x) t * w x t)
    (mul_nonneg (Real.exp_pos (ξ x * ψ t)).le (add_nonneg (nn true t) (nn false t)))
  have hw₀ : 0 < weight (a x) (b x) t := Real.exp_pos _
  have hs₀ : 0 < weight r s t := Real.exp_pos _
  have small : κ ≤ δ := (min_le_left _ _).trans (mul_le_of_le_one_left hd.le
    (Real.exp_le_one_iff.mpr (by linarith)))
  have easy (e : weight r s t = weight (a x) (b x) t) : κ * weight r s t ≤ weight (a x) (b x) t * w x t +
      exp (ξ x * ψ t) * (F true t + F false t) := by
    rw [e,mul_comm κ]
    exact (mul_le_mul_of_nonneg_left (small.trans (hw t)) hw₀.le).trans hb₀
  have hard (e : weight r s t = weight (m x*b x) (m x*a x) t)
      (h : min c d * weight (m x*b x) (m x*a x) t ≤ F true t + F false t) :
      κ * weight r s t ≤ weight (a x) (b x) t * w x t +
        exp (ξ x * ψ t) * (F true t + F false t) := by
    have he : E ≤ exp (ξ x * ψ t) := Real.exp_le_exp.mpr
      ((neg_le_neg (show |ξ x * ψ t| ≤ |ξ x| by
        rw [abs_mul,abs_of_pos (ψ_bounds _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (ψ_bounds _).2.1)).trans (neg_abs_le _))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hs₀.le).trans ?_
    rw [mul_assoc,e]
    exact (mul_le_mul he h (mul_nonneg (lt_min hc hd').le (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans (le_add_of_nonneg_left
        (mul_nonneg hw₀.le (hd.le.trans (hw t))))
  by_cases ht : |t| ≤ 2
  · have hr : weight r s t ≤ 1 := by
      simpa using weight_bound (le_min (lt_min ha (mul_pos hm hb)).le
        (lt_min hb (mul_pos hm ha)).le) t
    have hg : W ≤ weight (a x) (b x) t := by
      apply Real.exp_le_exp.mpr
      have ht' := abs_le.mp ht
      nlinarith [mul_le_mul_of_nonneg_left (max_le (show -t ≤ 2 by linarith) zero_le_two) ha.le,
        mul_le_mul_of_nonneg_left (max_le ht'.2 zero_le_two) hb.le]
    exact (mul_le_of_le_one_right hp.le hr).trans ((min_le_left _ _).trans
      ((mul_le_mul hg (hw _) hd.le hw₀.le).trans hb₀))
  rcases le_total t 0 with h|h
  · rw [abs_of_nonpos h] at ht
    by_cases hu : m x*b x < a x
    · apply hard (by simp [weight,r,min_eq_right hu.le,max_eq_right h])
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
        ((hL t (le_of_not_ge ht) hu).trans (le_add_of_nonneg_right (nn false t)))
    exact easy (by simp [weight,r,min_eq_left (le_of_not_gt hu),max_eq_right h])
  · rw [abs_of_nonneg h] at ht
    by_cases hu : m x*a x < b x
    · apply hard (by simp [weight,s,min_eq_right hu.le,max_eq_right (neg_nonpos.mpr h)])
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
        ((hR t (le_of_not_ge ht) hu).trans (le_add_of_nonneg_left (nn true t)))
    exact easy (by simp [weight,s,min_eq_left (le_of_not_gt hu),max_eq_right (neg_nonpos.mpr h)])

private theorem nearby_data (h : Data x u p i l a b m ξ w z) :
    ∀ᶠ y in 𝓝 x, nearData y u p i l a b m ξ w z := by
  obtain ⟨ha,hb,hm,hl,hn⟩ := h.pos
  obtain ⟨δ,hd,hδ⟩ := h.lower
  have ml : ∀ᶠ y in 𝓝 x, m y*b y ≤ a y → p true = some i := by
    by_cases q : p true = some i
    · exact .of_forall fun _ _ => q
    exact ((h.left.continuousAt.eventually_lt (h.degree.mul h.right).continuousAt
      (not_le.mp (mt h.markL.mpr q)))).mono fun _ t j => (t.not_ge j).elim
  have mr : ∀ᶠ y in 𝓝 x, m y*a y ≤ b y → p false = some i := by
    by_cases q : p false = some i
    · exact .of_forall fun _ _ => q
    exact ((h.right.continuousAt.eventually_lt (h.degree.mul h.left).continuousAt
      (not_le.mp (mt h.markR.mpr q)))).mono fun _ t j => (t.not_ge j).elim
  filter_upwards [h.angular.eventually_analyticAt,h.left.eventually_analyticAt,
    h.right.eventually_analyticAt,h.degree.eventually_analyticAt,h.extra.eventually_analyticAt,
    h.out.eventually_analyticAt,h.src.eventually_analyticAt,hδ.eventually_nhds,
    h.left.continuousAt.eventually (lt_mem_nhds ha),h.right.continuousAt.eventually (lt_mem_nhds hb),
    h.degree.continuousAt.eventually (lt_mem_nhds hm), h.angular.continuousAt.eventually (lt_mem_nhds hl),
    h.angular.continuousAt.eventually (gt_mem_nhds hn),ml,mr]
    with y L A B M E U Z H ha' hb' hm' hl' hn' ml' mr'
  exact ⟨h.unit,L,A,B,M,E,U,Z,⟨δ,hd,H⟩,⟨ha',hb',hm',hl',hn'⟩,ml',mr',h.sum⟩

private theorem nearby_regular (e : BareExponents n) : ∀ᶠ x in 𝓝 (center e),
    ContDiffAt ℝ ∞ (equation e) x ∧ ContDiffAt ℝ ∞ (massAt e) x := by
  obtain ⟨L,R⟩ := data e
  have h₀ : 1 < P n (center e) * Q n (center e) := by rw [P₀,Q₀]; exact e.PQ_gt_one
  filter_upwards [nearby_data L,nearby_data R,
    (R.degree.mul L.degree).continuousAt.eventually (lt_mem_nhds h₀)] with x D J hp
  have reg (k : ℕ∞ω) (hk : Orders k) (hω : k ≠ ω) :
      ContDiffAt ℝ k (equation e) x ∧ ContDiffAt ℝ k (massAt e) x := by
    have f := nearFloor D
    have g := nearFloor J
    obtain ⟨u,hu,hu'⟩ := nearRow D J hk hω hp g
    obtain ⟨v,hv,hv'⟩ := nearRow J D hk hω (hp.trans_eq (mul_comm ..)) f
    have hn : ContDiffAt ℝ k (normalized (marks e) (system n)) x := by
      apply (((expLine_smooth x).mul hu).prodMk hv).congr_of_eventuallyEq
      filter_upwards [hu',hv'] with y hy hz
      let X₀ := (expLine y.2.2 * u y,v y)
      let d := system n y.1
      have he : W d X₀ = S (marks e) d y.2.2 (reconstructAt e y) := by
        rw [recon_eq]
        apply Prod.ext
        · funext t
          change weight (A n y) (B n y) t * (expLine y.2.2 t * u y t) =
            Real.exp (y.2.2*ψ t) * conv d.G (power d.Q (Vv e y)) t -
            Real.exp (y.2.2*ψ t) * cutRow (marks e) true d.G d.Q (Vv e y) t
          rw [expLine_apply,mul_left_comm,hy,← mul_sub]
          rfl
        · funext t
          change weight (B n y) (A n y) t * v y t =
            convRev d.G (power d.P (U e y)) t - cutRow (marks e) false d.G d.P (U e y) t
          rw [hz,← reverse_lag]
          simp only [reduced,cutRow,Bool.false_eq_true,ite_false,← convRev_eq]
          rfl
      exact W_injective d ((W_coordinates d ⟨X₀,he⟩).trans he.symm)
    obtain ⟨hm,hs⟩ := nearMoment D hk hω (q := fun y => P n y+1)
      (J.degree.add analyticAt_const) (add_pos J.pos.2.2.1 one_pos) f
    exact ⟨(contDiffAt_snd.fst.sub hn).prodMk hs,contDiffAt_const.mul hm⟩
  have h (j : ℕ) := reg j (.inr ⟨j,rfl⟩) (by simp)
  exact ⟨contDiffAt_infty.mpr fun j => (h j).1,contDiffAt_infty.mpr fun j => (h j).2⟩

/- Openness of the vertical isomorphisms and local uniqueness identify the
same implicit function at every point of one neighbourhood. -/
private theorem nearby_inverse (e : BareExponents n) : ∀ᶠ x in 𝓝 (center e),
    (fderiv ℝ (equation e) x ∘L .inr ℝ Param Tangent).IsInvertible := by
  have hr := (regular e).1
  have nz : (∞ : ℕ∞ω) ≠ 0 := by decide
  let T := fun y => fderiv ℝ (equation e) y ∘L .inr ℝ Param Tangent
  have ht : ContinuousAt T (center e) :=
    (hr.continuousAt_fderiv nz).clm_comp continuousAt_const
  obtain ⟨L,hL⟩ := partial_inverse e (hr.differentiableAt nz)
  have hi : IsUnit (T (center e)) := ⟨L.toUnit,hL⟩
  have hop : ∀ᶠ f in 𝓝 (T (center e)), IsUnit f :=
    IsOpen.mem_nhds (s := {f : Tangent →L[ℝ] Tangent | IsUnit f})
      (Units.isOpen (R := Tangent →L[ℝ] Tangent)) hi
  filter_upwards [ht.eventually hop] with y hy
  obtain ⟨J,hJ⟩ := (show IsUnit (T y) from hy)
  exact ⟨ContinuousLinearEquiv.ofUnit J,hJ⟩

private theorem smooth_branch (e : BareExponents n) :
    ∃ g : Param → Tangent, g (coord e) = point e ∧
      (∀ᶠ y in 𝓝 (coord e), ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
        g y = lifted e d ∧ (g y).2 = 0 ∧
        reconstructAt e (y,g y) = fields (profile d) ∧ massAt e (y,g y) = total d := by
  obtain ⟨g,hg,hd,hzero,hu⟩ := implicit_chart e (by decide : (∞ : ℕ∞ω) ≠ 0) (regular e).1
  have htop : ∀ᶠ y in 𝓝 (coord e), ContDiffAt ℝ ∞ g y := by
    let z : Param → Z := fun y => (y,g y)
    have hbase : z (coord e) = center e := by unfold z; rw [hg]; rfl
    have hz : ContDiffAt ℝ 1 z (coord e) :=
      contDiffAt_id.prodMk (hd.of_le (by simp))
    have hc : Tendsto z (𝓝 (coord e)) (𝓝 (center e)) := hbase ▸ hz.continuousAt
    filter_upwards [hz.eventually (by simp),hzero.eventually_nhds,hc.eventually (nearby_regular e),
      hc.eventually (nearby_inverse e)] with y hy he hf hi
    have nz : (∞ : ℕ∞ω) ≠ 0 := by decide
    apply (hf.1.contDiffAt_implicitFunction nz hi).congr_of_eventuallyEq
    filter_upwards [he,hy.continuousAt.eventually
      (hf.1.eventually_apply_eq_iff_implicitFunction nz hi)] with w hw hu'
    exact (hu'.mp (hw.trans he.self_of_nhds.symm)).symm
  have hm : ∀ᶠ y in 𝓝 (coord e), Compatible (marks e) (system n y) := by
    obtain ⟨a,b,c,d,_⟩ := rates_analytic e
    exact compatible_near (p := system n) (by rw [system_coord]; exact compatible e)
      a.continuousAt b.continuousAt c.continuousAt d.continuousAt
  have hnear : ∀ᶠ y in 𝓝 (coord e), ∀ d : BareExponents n, coord d = y →
      g (coord d) = lifted e d ∧ (g (coord d)).2 = 0 ∧
      reconstructAt e (coord d,g (coord d)) = fields (profile d) ∧
      massAt e (coord d,g (coord d)) = total d := by
    apply eventually_admissible
    intro d ht
    have hl : Tendsto (fun i => (coord (d i),lifted e (d i))) atTop (𝓝 (center e)) :=
      ht.prodMk_nhds (lifted_limit ht)
    filter_upwards [hl.eventually hu,ht.eventually hm] with i hi hc
    change Compatible (marks e) (system n (coord (d i))) at hc
    rw [system_coord] at hc
    obtain ⟨hr,hf⟩ := lift_at (d i) hc
    have heq : g (coord (d i)) = lifted e (d i) := by
      apply hi.mp
      simp only [equation,TailsAndChart.residual,normalized,phaseIntegrand,system_coord]
      exact hr
    rw [heq]
    simp only [massAt,reconstructAt,system_coord]
    exact ⟨trivial,rfl,hf,congrArg (energy n (cylOfExponents (d i).toGlobal)) hf⟩
  refine ⟨g,hg,htop,?_⟩
  filter_upwards [hnear] with y hy d he
  subst y
  exact hy d rfl


private theorem near_joint (e : BareExponents n) :
    ∃ ε > 0, ∃ (C L : Param → ℝ) (H : Param → Fields),
      L = Real.log ∘ C ∧ ∀ᶠ y in 𝓝 (coord e),
      ContDiffAt ℝ ∞ C y ∧ ContDiffAt ℝ ∞ L y ∧ ContDiffAt ℝ ∞ H y ∧
      ∀ d : BareExponents n, coord d = y →
        C y = (sharpSWConstant d).toReal ∧ L y = Real.log (sharpSWConstant d).toReal ∧
        ∃ (u v : C₀(ℝ,ℝ)) (U V F G : EuclideanSpace ℝ (Fin n) → ℝ),
          IsBarePotentialSystem d U V ∧ IsBareExtremal d F G ∧
          IsCenteredNormalization d U V F G ∧
          (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F x| ^ d.p) = 1/2 ∧
          (∫ t in Iio (0:ℝ), u t ^ (d.P+1)) = (∫ t in Ioi (0:ℝ), u t ^ (d.P+1)) ∧
          (∀ t, 0 < u t ∧ 0 < v t ∧ (H y).1 t = Real.exp (ε*|t|) * u t ∧
            (H y).2 t = Real.exp (ε*|t|) * v t) ∧
          ∀ t : ℝ, ∀ x, ‖x‖ = Real.exp t →
            u t = Real.exp (d.a*t) * U x ∧ v t = Real.exp (d.b*t) * V x := by
  obtain ⟨g,hg,hd,he⟩ := smooth_branch e
  obtain ⟨ε,hε,H,hH,hh,_⟩ := weighted_fields e
  let z : Param → Z := fun y => (y,g y)
  let M := massAt e ∘ z
  let C := fun y : Param => M y ^ (1-y.1-y.2.1)
  have hbase : z (coord e) = center e := by unfold z; rw [hg]; rfl
  have hz : Tendsto z (𝓝 (coord e)) (𝓝 (center e)) := by
    rw [← hbase]
    exact (contDiffAt_id.prodMk hd.self_of_nhds).continuousAt
  have hp : 0 < massAt e (center e) := (base_mass e).symm ▸ total_pos e
  refine ⟨ε,hε,C,Real.log ∘ C,H ∘ z,rfl,?_⟩
  filter_upwards [hd,he,hz.eventually hh,hz.eventually (hH.eventually (by simp)),
    hz.eventually (nearby_regular e),hz.eventually ((regular e).2.continuousAt.eventually
      (lt_mem_nhds hp))] with y dy hy hv ht hm hpos
  have hz' : ContDiffAt ℝ ∞ z y := contDiffAt_id.prodMk dy
  have hm' : ContDiffAt ℝ ∞ M y := hm.2.comp y hz'
  have hp' : 0 < M y := hpos
  have hC : ContDiffAt ℝ ∞ C y := hm'.rpow (by fun_prop) hp'.ne'
  refine ⟨hC,hC.log (Real.rpow_pos_of_pos hp' _).ne',(ht.of_le le_top).comp y hz',?_⟩
  intro d hd'
  subst y
  have hval : C (coord d) = (sharpSWConstant d).toReal := by
    dsimp only [C,M,Function.comp_apply,z]
    rw [(hy d rfl).2.2.2]
    exact (profile_energy d).2.symm
  have hw : reconstructAt e (z (coord d)) = fields (profile d) := (hy d rfl).2.2.1
  obtain ⟨hsol,hext,hcen⟩ := profile_physical d
  refine ⟨hval,congrArg Real.log hval,(profile d).1,(profile d).2,
    (physicalPairOfFields d.toGlobal (profile d)).1,(physicalPairOfFields d.toGlobal (profile d)).2,
    (optimizerOfFields d.toGlobal (profile d)).1,(optimizerOfFields d.toGlobal (profile d)).2,
    hsol,hext,hcen,?_,median_balance d,?_,?_⟩
  · rw [radial_inputs]
    exact (median_radius d zero_lt_one).mpr rfl
  · intro t
    have hh' := hv t
    rw [hw] at hh'
    exact ⟨(optimal d).1.2.1.pos t,(optimal d).1.2.2.1.pos t,hh'⟩
  · intro t x hx
    simp only [physicalPairOfFields,hx]
    exact ⟨physical_log d.a d.β _ t,physical_log d.b d.γ _ t⟩

end FixedChart

section PhysicalChart
open Bare Global SmoothAnalytic Unconditional TailsAndChart SmoothDependence LiebExistence
open Thm6IFT Thm6IFT.Scale Thm6IFT.Physical
open scoped BoundedContinuousFunction
open private Diagonal.multiplier Diagonal.multiplier_ae
  from HlsLean.Foundations.SmoothAnalyticHessian
variable {a b m l ξ q : Z → ℝ} {w z : Z → C(EReal,ℝ)} {p : Marks} {i : Bool}
    {u : Space n} {x : Z}

private theorem nearOuter (D : nearData x u p i l a b m ξ w z)
    (h : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x)
    {d : ℝ} (he : d < min (q x * min (a x) (m x*b x)) (q x * min (b x) (m x*a x))) :
    Family ∞ x (fun y t =>
      Real.exp (d*|t|) * raw u p i l a b m ξ w z y t ^ q y) := by
  refine Family.infty fun j => ?_
  have H := nearPowered D (k := j) (c := fun _ => -d) (d := fun _ => -d)
    (.inr ⟨j,rfl⟩) (by simp) h hq analyticAt_const analyticAt_const hp
    (by linarith [(lt_min_iff.mp he).1]) (by linarith [(lt_min_iff.mp he).2])
  simpa only [weight_same,neg_neg] using H

private theorem nearInner (a b m l ξ : Z → ℝ) (w z : Z → C(EReal,ℝ)) (u : Space n) (h : p true ≠ some i)
    (y : Z) {t : ℝ} (ht : t ≤ 0) :
    raw u p i l a b m ξ w z y t = Real.exp (a y * t) * w y t := by
  have hl : χ p i true t = 0 := by
    simp [χ,h]
  have hr : χ p i false t = 0 := by simp [χ,Real.smoothTransition.zero_of_nonpos ht]
  simp only [raw,rowRecon,hl,hr,zero_mul,add_zero,mul_zero,weight,max_eq_right ht,
    max_eq_left (neg_nonneg.mpr ht),mul_zero,sub_zero,neg_mul_neg]

private theorem nearInner_power (D : nearData x u p i l a b m ξ w z) (hq : AnalyticAt ℝ q x) :
    Family ∞ x (fun y r => w y (inside r) ^ q y) := by
  obtain ⟨δ,hd,hδ⟩ := D.lower
  have hu (t : EReal) : δ ≤ w x t := by
    induction t using EReal.rec with
    | bot =>
      exact ge_of_tendsto (((w x).continuous.tendsto _).comp EReal.tendsto_coe_atBot)
        (.of_forall fun s => (hδ.self_of_nhds s).1)
    | coe t => exact (hδ.self_of_nhds t).1
    | top =>
      exact ge_of_tendsto (((w x).continuous.tendsto _).comp EReal.tendsto_coe_atTop)
        (.of_forall fun s => (hδ.self_of_nhds s).1)
  have hw : Family ∞ x (fun y r => w y (inside r)) :=
    ⟨_,innerMap.contDiff.contDiffAt.comp x D.out.contDiffAt,.of_forall fun _ _ => rfl⟩
  exact hw.pow hd (fun r => hu (inside r)) hq.contDiffAt

private theorem nearGlue (D : nearData x u p i l a b m ξ w z) (h : p true ≠ some i)
    (hf : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) {k d : ℝ}
    (he : d < min (q x * min (a x) (m x*b x)) (q x * min (b x) (m x*a x)))
    (hk' : k < a x * q x + d) :
    ∃ F : Z → Bnd, ContDiffAt ℝ ∞ F x ∧
      ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → (max r 1) ^ (-k) * F y r =
        value a q (raw u p i l a b m ξ w z) y (Real.log r) := by
  have hg := nearOuter D hf hq hp he
  have ht : AnalyticAt ℝ (fun y => a y*q y+d-k) x :=
    ((D.left.mul hq).add analyticAt_const).sub analyticAt_const
  have hJ := Family.half (k := ∞) ht (sub_pos.mpr hk') false
  let v := value a q (raw u p i l a b m ξ w z)
  have hout : Family ∞ x (fun y r => (max r 1)^k * v y (outside r)) := by
    apply (pull (hJ.mul hg) outside).congr
    obtain ⟨κ,hκ,hb⟩ := nearBaseline D 0
    filter_upwards [hb] with y hy r
    let t := outside r
    have hr := zero_lt_one.trans_le (le_max_right r (1:ℝ))
    have hv : 0 ≤ t := Real.log_nonneg (le_max_right _ _)
    have hu := (mul_pos hκ (Real.exp_pos _)).trans_le (hy t)
    have hpos : 0 < raw u p i l a b m ξ w z y t := pos_of_mul_pos_right hu (Real.exp_pos _).le
    change Real.exp (-(a y*q y+d-k) * max (if false then -t else t) 0) *
      (Real.exp (d * |t|) * raw u p i l a b m ξ w z y t ^ q y) = (max r 1)^k * v y t
    simp only [Bool.false_eq_true,ite_false,max_eq_left hv,abs_of_nonneg hv,v,value]
    rw [Real.mul_rpow (Real.exp_pos _).le hpos.le,← Real.exp_mul,Real.rpow_def_of_pos hr,
      ← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    change Real.exp _ * _ = Real.exp (t*k + -(a y*t)*q y) * _
    congr 2
    ring
  obtain ⟨I,hI,hI'⟩ := nearInner_power D hq
  obtain ⟨O,hO,hO'⟩ := hout
  let T : Bnd →L[ℝ] Bnd := BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun _ => 1,continuous_const⟩
  refine ⟨fun y => I y + O y - T (I y),
    (hI.add hO).sub (T.contDiff.contDiffAt.comp x hI),?_⟩
  filter_upwards [hI',hO'] with y hi ho r hr
  have H (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) : I y s = v y (Real.log s) := by
    rw [hi]
    have he : inside s = (Real.log s : EReal) := by
      change ENNReal.log (ENNReal.ofReal (min s 1)) = _
      rw [min_eq_left hs',ENNReal.log_ofReal_of_pos hs]
    unfold v value
    rw [he,nearInner a b m l ξ w z u h y (Real.log_nonpos hs.le hs'),← mul_assoc,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,one_mul]
  change (max r 1)^(-k) * (I y r + O y r - I y 1) = v y (Real.log r)
  rw [ho]
  rcases le_total r 1 with hr'|hr'
  · have he : outside r = Real.log 1 := congrArg Real.log (max_eq_right hr')
    rw [H r hr hr',H 1 one_pos le_rfl,he,max_eq_right hr',Real.one_rpow,Real.one_rpow,
      one_mul,one_mul,add_sub_cancel_right]
  · have he : outside r = Real.log r := congrArg Real.log (max_eq_left hr')
    have hi' : I y r = I y 1 := by
      rw [hi,hi]
      have hh : inside r = inside 1 := by simp only [inside,ContinuousMap.coe_mk,min_eq_right hr',min_self]
      rw [hh]
    rw [hi',add_sub_cancel_left,he,max_eq_left hr',← mul_assoc,← Real.rpow_add hr,
      neg_add_cancel,Real.rpow_zero,one_mul]

private theorem nearLift {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)] (hs : 0 < s)
    (D : nearData x u p i l a b m ξ w z) (h : p true ≠ some i)
    (hf : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) {k j d : ℝ}
    (he : d < min (q x * min (a x) (m x*b x)) (q x * min (b x) (m x*a x)))
    (hk' : k < a x * q x + d) (hj₀ : 0 < j) (hj' : j < k) (hb : n < j*s)
    {c : Z → ℝ} (hc : ContDiffAt ℝ ∞ c x) :
    ∃ (R : Z → C₀(Space n,ℝ)) (Y : Z → Fixed n s),
      ContDiffAt ℝ ∞ R x ∧ ContDiffAt ℝ ∞ Y x ∧ ∀ᶠ y in 𝓝 x,
        (Y y : Space n → ℝ) =ᵐ[volume] R y ∧
        ∀ v : Space n, v ≠ 0 → R y v =
          c y * value a q (raw u p i l a b m ξ w z) y (Real.log ‖v‖) := by
  obtain ⟨F,hF,he'⟩ := nearGlue D h hf hq hp he hk'
  have hk₀ := hj₀.trans hj'
  have hg := envelope_mem (n := n) hj₀ hs hb
  let L := (vanish (envelope n hk₀)).comp (radialMap n)
  let K := (vanish (envelope n (sub_pos.mpr hj'))).comp (radialMap n)
  let T := Diagonal.multiplier hg
  let G := fun y => c y • F y
  have hG : ContDiffAt ℝ ∞ G x := hc.smul hF
  refine ⟨L ∘ G,T ∘ K ∘ G,L.contDiff.contDiffAt.comp x hG,
    T.contDiff.contDiffAt.comp x (K.contDiff.contDiffAt.comp x hG),?_⟩
  filter_upwards [he'] with y hy
  constructor
  · refine (Diagonal.multiplier_ae hg (K (G y))).trans (ae_of_all _ fun v => ?_)
    change (max ‖v‖ 1)^(-(k-j)) * G y ‖v‖ * (max ‖v‖ 1)^(-j) =
      (max ‖v‖ 1)^(-k) * G y ‖v‖
    rw [mul_right_comm,← Real.rpow_add (zero_lt_one.trans_le (le_max_right _ _))]
    congr 2
    ring
  · intro v hv
    change (max ‖v‖ 1)^(-k) * (c y * F y ‖v‖) = _
    rw [mul_left_comm,hy _ (norm_pos_iff.mpr hv)]

private theorem lift_open {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)] (hs : 0 < s)
    (D : Data x u p i l a b m ξ w z) (h : a x < m x*b x)
    (hf : Floor x a b m (raw u p i l a b m ξ w z))
    (hq : AnalyticAt ℝ q x) (hp : 0 < q x) (hb : a x * q x * s = n)
    {c : Z → ℝ} (hc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ c y) :
    ∃ (R : Z → C₀(Space n,ℝ)) (Y : Z → Fixed n s),
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y) ∧ (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) ∧ ∀ᶠ y in 𝓝 x,
        (Y y : Space n → ℝ) =ᵐ[volume] R y ∧
        ∀ v : Space n, v ≠ 0 → R y v =
          c y * value a q (raw u p i l a b m ξ w z) y (Real.log ‖v‖) := by
  obtain ⟨R,Y,_,_,he⟩ := Physical.lift hs D h hf hq hp hb hc.self_of_nhds
  obtain ⟨ha,hr,hm,_⟩ := D.pos
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (mul_pos hp (lt_min ha (mul_pos hm hr)))
    (mul_pos hp (lt_min hr (mul_pos hm ha))))
  obtain ⟨k,hk,hk'⟩ := exists_between (lt_add_of_pos_right (a x * q x) hd)
  obtain ⟨j,hj,hj'⟩ := exists_between hk
  have h₁ := (mul_pos ha hp).trans hj
  have h₂ : (n:ℝ) < j*s := hb ▸ mul_lt_mul_of_pos_right hj hs
  have hL := D.left.continuousAt
  have hR := D.right.continuousAt
  have hM := D.degree.continuousAt
  have hQ := hq.continuousAt
  have H : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y ∧ ContDiffAt ℝ ∞ Y y := by
    filter_upwards [nearby_data D,hq.eventually_analyticAt,hQ.eventually (lt_mem_nhds hp),
      ((hQ.mul (hL.min (hM.mul hR))).min (hQ.mul (hR.min (hM.mul hL)))).eventually (lt_mem_nhds hd'),
      ((hL.mul hQ).add continuousAt_const).eventually (lt_mem_nhds hk'),
      hc,he.eventually_nhds] with y J Hq Hq' Hd Hk Hc He
    obtain ⟨R',Y',A,B,h'⟩ := nearLift hs J (mt D.markL.mp (not_le.mpr h)) (nearFloor J)
      Hq Hq' Hd Hk h₁ hj' h₂ Hc
    have k' : ∀ᶠ t in 𝓝 y, R t = R' t ∧ Y t = Y' t := by
      filter_upwards [He,h'] with t H H'
      have : NeZero n := ⟨(show 0 < n by exact_mod_cast (mul_pos (mul_pos ha hp) hs).trans_eq hb).ne'⟩
      have eq : (R t : Space n → ℝ) =ᵐ[volume] R' t :=
        (volume.ae_ne (0 : Space n)).mono fun v hv => (H.2 v hv).trans (H'.2 v hv).symm
      exact ⟨ZeroAtInftyContinuousMap.ext (congrFun (Measure.eq_of_ae_eq eq
        (R t).continuous (R' t).continuous)),Lp.ext (H.1.trans (eq.trans H'.1.symm))⟩
    exact ⟨A.congr_of_eventuallyEq (k'.mono fun _ k => k.1),
      B.congr_of_eventuallyEq (k'.mono fun _ k => k.2)⟩
  exact ⟨R,Y,H.mono fun _ t => t.1,H.mono fun _ t => t.2,he⟩

private theorem near_unweighted (e : BareExponents n)
    (hβ : e.β = 0) (hγ : e.γ = 0) :
    letI : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
    ∃ (U V F G : ℝ × ℝ × ℝ × ℝ → C₀(EuclideanSpace ℝ (Fin n),ℝ))
      (U₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.P+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (V₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal (e.Q+1))
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (F₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.p)
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (G₀ : ℝ × ℝ × ℝ × ℝ → Lp ℝ (ENNReal.ofReal e.q)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ∀ᶠ y in 𝓝 (coord e),
      ContDiffAt ℝ ∞ U y ∧
      ContDiffAt ℝ ∞ V y ∧
      ContDiffAt ℝ ∞ F y ∧
      ContDiffAt ℝ ∞ G y ∧
      ContDiffAt ℝ ∞ U₀ y ∧
      ContDiffAt ℝ ∞ V₀ y ∧
      ContDiffAt ℝ ∞ F₀ y ∧
      ContDiffAt ℝ ∞ G₀ y ∧
        (U₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] U y ∧
        (V₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] V y ∧
        (F₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] F y ∧
        (G₀ y : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] G y ∧
      ∀ d : BareExponents n,
        (1/d.p,1/d.q,d.β,d.γ) = y → d.β = 0 → d.γ = 0 →
        IsBarePotentialSystem d (U y) (V y) ∧ IsBareExtremal d (F y) (G y) ∧
        IsCenteredNormalization d (U y) (V y) (F y) (G y) ∧
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2 := by
  let : Fact (1 ≤ ENNReal.ofReal (e.P+1)) :=
    ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.P_pos.le)⟩
  let : Fact (1 ≤ ENNReal.ofReal (e.Q+1)) :=
    ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left e.Q_pos.le)⟩
  let : Fact (1 ≤ ENNReal.ofReal e.p) := ⟨ENNReal.one_le_ofReal.mpr e.hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal e.q) := ⟨ENNReal.one_le_ofReal.mpr e.hq.le⟩
  obtain ⟨D,J⟩ := data e
  obtain ⟨ha,hb⟩ := unweighted_gaps e hβ hγ
  obtain ⟨ha',hb'⟩ := floors e
  obtain ⟨_,hm⟩ := regular e
  have hpos : 0 < massAt e (center e) := (base_mass e).symm ▸ total_pos e
  have hp := (nearby_regular e).and (hm.continuousAt.eventually (lt_mem_nhds hpos))
  have hf : ∀ᶠ x in 𝓝 (center e), ContDiffAt ℝ ∞ (fun y : Z => massAt e y ^ (-y.1.1)) x := by
    filter_upwards [hp] with x hx
    exact hx.1.2.rpow (by fun_prop) (show 0 < massAt e x from hx.2).ne'
  have hg : ∀ᶠ x in 𝓝 (center e), ContDiffAt ℝ ∞ (fun y : Z => massAt e y ^ (-y.1.2.1)) x := by
    filter_upwards [hp] with x hx
    exact hx.1.2.rpow (by fun_prop) (show 0 < massAt e x from hx.2).ne'
  obtain ⟨R,R₀,hR,hR₀,er⟩ := lift_open (s := e.P+1) (q := fun _ => 1)
    (c := fun _ => 1) (add_pos e.P_pos one_pos) D ha ha' analyticAt_const one_pos
    (by rw [A₀,hβ,sub_zero,mul_one]; exact (first_exponent e).1) (.of_forall fun _ => contDiffAt_const)
  obtain ⟨S,S₀,hS,hS₀,es⟩ := lift_open (s := e.Q+1) (q := fun _ => 1)
    (c := fun _ => 1) (add_pos e.Q_pos one_pos) J hb hb' analyticAt_const one_pos
    (by rw [B₀,hγ,sub_zero,mul_one]; exact (second_exponent e).1) (.of_forall fun _ => contDiffAt_const)
  obtain ⟨F,F₀,hF,hF₀,ef⟩ := lift_open e.p_pos D ha ha' J.degree J.pos.2.2.1
    (by rw [A₀,P₀,hβ,sub_zero]; exact (first_exponent e).2) hf
  obtain ⟨G,G₀,hG,hG₀,eg⟩ := lift_open e.q_pos J hb hb' D.degree D.pos.2.2.1
    (by rw [B₀,Q₀,hγ,sub_zero]; exact (second_exponent e).2) hg
  obtain ⟨g,hg₀,hd,he⟩ := smooth_branch e
  let z : Param → Z := fun y => (y,g y)
  have hz : ContDiffAt ℝ ∞ z (coord e) := contDiffAt_id.prodMk hd.self_of_nhds
  have ht : z (coord e) = center e := by unfold z; rw [hg₀]; rfl
  rw [← ht] at hR hS hF hG hR₀ hS₀ hF₀ hG₀ er es ef eg
  refine ⟨R ∘ z,S ∘ z,F ∘ z,G ∘ z,R₀ ∘ z,S₀ ∘ z,F₀ ∘ z,G₀ ∘ z,?_⟩
  filter_upwards [he,hd,hz.continuousAt.eventually er,hz.continuousAt.eventually es,
    hz.continuousAt.eventually ef,hz.continuousAt.eventually eg,
    hz.continuousAt.eventually hR,hz.continuousAt.eventually hS,hz.continuousAt.eventually hF,
    hz.continuousAt.eventually hG,hz.continuousAt.eventually hR₀,hz.continuousAt.eventually hS₀,
    hz.continuousAt.eventually hF₀,hz.continuousAt.eventually hG₀]
    with y hy hy' hu hv hf' hg' dR dS dF dG dr ds df dg
  have dz : ContDiffAt ℝ ∞ z y := contDiffAt_id.prodMk hy'
  refine ⟨dR.comp _ dz,dS.comp _ dz,dF.comp _ dz,dG.comp _ dz,dr.comp _ dz,
    ds.comp _ dz,df.comp _ dz,dg.comp _ dz,hu.1,hv.1,hf'.1,hg'.1,?_⟩
  intro d hdy hdβ hdγ
  obtain ⟨_,_,hw,hm'⟩ := hy d hdy
  have hid : (z y).1 = coord d := hdy.symm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := base_identification e d hid hw hdβ hdγ
  change massAt e (z y) = total d at hm'
  have hU (v : Space n) (hne : v ≠ 0) :
      R (z y) v = (physicalPairOfFields d.toGlobal (profile d)).1 v := by
    have hh := hu.2 v hne
    change R (z y) v = 1 * Physical.value (A n) (fun _ => 1) (U e) (z y) _ at hh
    rw [hh,one_mul,Physical.value,Real.rpow_one,h₁,h₅]
    exact (phys_cyl d v hne).1.symm
  have hV (v : Space n) (hne : v ≠ 0) :
      S (z y) v = (physicalPairOfFields d.toGlobal (profile d)).2 v := by
    have hh := hv.2 v hne
    change S (z y) v = 1 * Physical.value (B n) (fun _ => 1) (Vv e) (z y) _ at hh
    rw [hh,one_mul,Physical.value,Real.rpow_one,h₂,h₆]
    exact (phys_cyl d v hne).2.symm
  have hinput (v : Space n) (hne : v ≠ 0) : F (z y) v = fRad d ‖v‖ := by
    have hh := hf'.2 v hne
    change F (z y) v = massAt e (z y) ^ (-(z y).1.1) *
      Physical.value (A n) (P n) (U e) (z y) _ at hh
    rw [hh,Physical.value,hm',hid,h₁,h₃,h₅,← (phys_cyl d v hne).1]
    rfl
  have hother (v : Space n) (hne : v ≠ 0) : G (z y) v = gRad d ‖v‖ := by
    have hh := hg'.2 v hne
    change G (z y) v = massAt e (z y) ^ (-(z y).1.2.1) *
      Physical.value (B n) (Q n) (Vv e) (z y) _ at hh
    rw [hh,Physical.value,hm',hid,h₂,h₄,h₆,← (phys_cyl d v hne).2]
    rfl
  obtain ⟨hsol,hext,hcen,hmed⟩ := continuous_representatives d _ _ _ _ hU hV hinput hother
  exact ⟨hsol,hext,hcen,hmed⟩

end PhysicalChart

section OpenBall
open PureBare

private lemma physical_ball (e : BareExponents n) {Good : Coordinates → Prop}
    (h : ∀ᶠ y in 𝓝 (coordinates e), Good y) :
    ∃ r > 0, let s := Metric.ball (coordinates e) r
             (∀ y ∈ s, Good y) ∧ (e.β = 0 → e.γ = 0 →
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
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2) := by
  by_cases hw : e.β = 0 ∧ e.γ = 0
  · let : Fact (1 ≤ ENNReal.ofReal ((toBare e).P+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left (toBare e).P_pos.le)⟩
    let : Fact (1 ≤ ENNReal.ofReal ((toBare e).Q+1)) :=
      ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_left (toBare e).Q_pos.le)⟩
    let : Fact (1 ≤ ENNReal.ofReal (toBare e).p) := ⟨ENNReal.one_le_ofReal.mpr (toBare e).hp.le⟩
    let : Fact (1 ≤ ENNReal.ofReal (toBare e).q) := ⟨ENNReal.one_le_ofReal.mpr (toBare e).hq.le⟩
    obtain ⟨U,V,F,G,U₀,V₀,F₀,G₀,H⟩ := near_unweighted (toBare e) hw.1 hw.2
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (h.and H)
    refine ⟨r,hr,fun y hy => (hsub hy).1,fun _ _ => ?_⟩
    refine ⟨U,V,F,G,U₀,V₀,F₀,G₀,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun _ hy => (hsub hy).2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.2.2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.2.2.2.2.1.contDiffWithinAt
    · exact fun _ hy => (hsub hy).2.2.2.2.2.2.2.2.1.contDiffWithinAt
    · intro y hy
      obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d,hs⟩ := (hsub hy).2
      exact ⟨a,b,c,d,fun D => hs (toBare D)⟩
  · obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨r,hr,fun _ hy => hsub hy,fun hb hg => (hw ⟨hb,hg⟩).elim⟩

/-- One open ball works for every order, including across the two threshold
hypersurfaces. On the unweighted face it also serves the eight physical maps.
The fixed Lebesgue representatives agree almost everywhere on the whole ball. -/
theorem pure_theorem_6_contDiffOn_open (e : BareExponents n) :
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
        (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |F y x| ^ d.p) = 1/2) := by
  obtain ⟨ε,hε,C,L,H,hL,hu⟩ := near_joint (toBare e)
  obtain ⟨r,hr,hball,hphys⟩ := physical_ball e hu
  refine ⟨Metric.ball (coordinates e) r,Metric.isOpen_ball,Metric.mem_ball_self hr,
    ⟨r,hr,rfl⟩,⟨ε,hε,C,L,H,?_,?_,?_,hL,?_⟩,hphys⟩
  · exact fun _ hy => (hball _ hy).1.contDiffWithinAt
  · exact fun _ hy => (hball _ hy).2.1.contDiffWithinAt
  · exact fun _ hy => (hball _ hy).2.2.1.contDiffWithinAt
  · exact fun y hy d => (hball y hy).2.2.2 (toBare d)

end OpenBall

/-! ### Spatial regularity

We work with the normalized derivatives on the logarithmic line. Adding a
constant to a signed solution of the differentiated equation makes both
rows positive. For the positive rows the small part of the singular lag can
absorb an arbitrarily small fraction of the incoming modulus. -/

section Spatial
open Global TailsAndChart
open MovingPlanes (RelativeLip Separated Modulus lag ProfileFacts)
open private MovingPlanes.rel_power MovingPlanes.rel_lipschitz MovingPlanes.lag_swap
  MovingPlanes.rel_of_improves MovingPlanes.improve_row
  from HlsLean.Foundations.MovingPlanesReg
open private bounded_remainder source_control from HlsLean.Foundations.TailsAndChart

variable {f g u v x y G K : ℝ → ℝ} {p q : ℝ} {k : ℕ}

private structure BC (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B

private def SmoothB : ℕ → (ℝ → ℝ) → Prop
  | 0, f => BC f
  | k+1, f => BC f ∧ Differentiable ℝ f ∧ SmoothB k (deriv f)

private lemma BC.posBound (h : BC f) : ∃ B > 0, ∀ t, ‖f t‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t => (hB t).trans (le_max_right _ _)⟩

private lemma BC.mem (h : BC f) : MemLp f ∞ volume := by
  obtain ⟨B,hB⟩ := h.bound
  exact memLp_top_of_bound h.cont.aestronglyMeasurable B (.of_forall hB)

private lemma BC.const (a : ℝ) : BC (fun _ => a) :=
  ⟨continuous_const,‖a‖,fun _ => le_rfl⟩

private lemma BC.add (a : BC f) (b : BC g) : BC (fun t => f t + g t) := by
  obtain ⟨A,hA⟩ := a.bound
  obtain ⟨B,hB⟩ := b.bound
  exact ⟨a.cont.add b.cont,A+B,fun t => (norm_add_le _ _).trans (add_le_add (hA t) (hB t))⟩

private lemma BC.mul (a : BC f) (b : BC g) : BC (fun t => f t * g t) := by
  obtain ⟨A,ha,hA⟩ := a.posBound
  obtain ⟨B,hB⟩ := b.bound
  exact ⟨a.cont.mul b.cont,A*B,fun t => (norm_mul_le _ _).trans
    (mul_le_mul (hA t) (hB t) (norm_nonneg _) ha.le)⟩

private lemma SmoothB.base (h : SmoothB k f) : BC f := by
  cases k with
  | zero => exact h
  | succ k => exact (show BC f ∧ _ from h).1

private lemma SmoothB.down (h : SmoothB (k+1) f) : SmoothB k f := by
  induction k generalizing f with
  | zero => exact h.base
  | succ k ih =>
    rw [SmoothB] at h ⊢
    exact ⟨h.1,h.2.1,ih h.2.2⟩

private lemma SmoothB.const (k : ℕ) (a : ℝ) : SmoothB k (fun _ => a) := by
  induction k generalizing a with
  | zero => exact BC.const a
  | succ k ih =>
    rw [SmoothB]
    exact ⟨BC.const a,differentiable_const _,by simpa using ih 0⟩

private lemma SmoothB.add (a : SmoothB k f) (b : SmoothB k g) :
    SmoothB k (fun t => f t + g t) := by
  induction k generalizing f g with
  | zero => exact a.base.add b.base
  | succ k ih =>
    rw [SmoothB] at a b ⊢
    refine ⟨a.1.add b.1,a.2.1.add b.2.1,?_⟩
    rw [show deriv (fun t => f t + g t) = _ from funext fun t => deriv_add (a.2.1 t) (b.2.1 t)]
    exact ih a.2.2 b.2.2

private lemma SmoothB.mul (a : SmoothB k f) (b : SmoothB k g) :
    SmoothB k (fun t => f t * g t) := by
  induction k generalizing f g with
  | zero => exact a.base.mul b.base
  | succ k ih =>
    have a₀ := a.down
    have b₀ := b.down
    rw [SmoothB] at a b ⊢
    refine ⟨a.1.mul b.1,a.2.1.mul b.2.1,?_⟩
    rw [show deriv (fun t => f t * g t) = _ from funext fun t => deriv_mul (a.2.1 t) (b.2.1 t)]
    exact (ih a.2.2 b₀).add (ih a₀ b.2.2)

private lemma SmoothB.sub (a : SmoothB k f) (b : SmoothB k g) :
    SmoothB k (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((SmoothB.const k (-1)).mul b)

private lemma SmoothB.lip (h : SmoothB (k+1) f) : ∃ L, LipschitzWith L f := by
  rw [SmoothB] at h
  obtain ⟨B,hB,b⟩ := h.2.2.base.posBound
  exact ⟨⟨B,hB.le⟩,lipschitzWith_of_nnnorm_deriv_le h.2.1 fun t => b t⟩

private lemma SmoothB.smooth (h : SmoothB k f) : ContDiff ℝ k f := by
  induction k generalizing f with
  | zero => simpa using h.base.cont
  | succ k ih =>
    rw [SmoothB] at h
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨h.2.1,by simp,ih h.2.2⟩

private lemma prod_lip (hf : BC f) (hg : BC g) {L M : ℝ≥0}
    (lf : LipschitzWith L f) (lg : LipschitzWith M g) :
    ∃ K, LipschitzWith K (fun t => f t * g t) := by
  obtain ⟨A,ha,hA⟩ := hf.posBound
  obtain ⟨B,hb,hB⟩ := hg.posBound
  refine ⟨⟨A*M+L*B,by positivity⟩,LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  have h₁ := lf.dist_le_mul s t
  have h₂ := lg.dist_le_mul s t
  rw [dist_eq_norm] at h₁ h₂ ⊢
  rw [show f s*g s - f t*g t = f s*(g s-g t) + (f s-f t)*g t by ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (hA s) h₂ (norm_nonneg _) ha.le))
    ((norm_mul_le _ _).trans (mul_le_mul h₁ (hB t) (norm_nonneg _) (by positivity)))).trans ?_)
  change A * (M * dist s t) + L * dist s t * B ≤ (A*M + L*B) * dist s t
  exact le_of_eq (by ring)

private structure PositiveLine (u : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < u t
  c1 : ContDiff ℝ 1 u
  bdd : BC u
  win : WindowRatio u
  rel : ∃ c ≥ 0, RelativeLip u c

private def score (u : ℝ → ℝ) (t : ℝ) := deriv u t / u t

private lemma PositiveLine.pow (hu : PositiveLine u) (hp : 0 < p) :
    PositiveLine (power p u) := by
  have hc : ContDiff ℝ 1 (power p u) :=
    hu.c1.rpow_const_of_ne (fun t => (hu.pos t).ne')
  obtain ⟨B,hB⟩ := hu.bdd.bound
  obtain ⟨c,hc',hr⟩ := hu.rel
  refine ⟨fun t => Real.rpow_pos_of_pos (hu.pos t) _,hc,⟨hc.continuous,B^p,fun t => ?_⟩,
    hu.win.power hu.pos hp,max 1 p * c,by positivity,MovingPlanes.rel_power hu.pos hp hc' hr⟩
  rw [power,Real.norm_of_nonneg (Real.rpow_pos_of_pos (hu.pos t) _).le]
  exact Real.rpow_le_rpow (hu.pos t).le ((le_abs_self _).trans (hB t)) hp.le

private lemma PositiveLine.lip (h : PositiveLine u) : ∃ L, LipschitzWith L u := by
  obtain ⟨c,hc,hr⟩ := h.rel
  obtain ⟨B,hB⟩ := h.bdd.bound
  exact ⟨_,MovingPlanes.rel_lipschitz hc hr fun t => (le_abs_self _).trans (hB t)⟩

private lemma PositiveLine.score_bc (h : PositiveLine u) : BC (score u) := by
  obtain ⟨c,hc,hr⟩ := h.rel
  obtain ⟨B,hB⟩ := h.bdd.bound
  have hd : LogBound u := (source_control hc one_pos h.pos hB h.win fun r _ _ x y hxy =>
    (hr x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hc)
      (h.pos x).le)).2
  obtain ⟨L,_,hb⟩ := hd
  refine ⟨(h.c1.continuous_deriv le_rfl).div h.bdd.cont fun t => (h.pos t).ne',L,fun t => ?_⟩
  rw [score,Real.norm_eq_abs,abs_div,abs_of_pos (h.pos t)]
  exact (div_le_iff₀ (h.pos t)).mpr (hb t)

private structure BaseRow (G : ℝ → ℝ) (q : ℝ) (u v : ℝ → ℝ) : Prop where
  src : PositiveLine v
  out : PositiveLine u
  deg : 0 < q
  int : Integrable G
  pos : ∀ᵐ z, 0 < G z
  sep : Separated G
  eq : u = conv G (power q v)

private def LinRow (G : ℝ → ℝ) (q : ℝ) (u v x y g : ℝ → ℝ) : Prop :=
  (fun t => u t * x t) = conv G (fun t => v t ^ q * (q*y t + g t))

private def Osc (x : ℝ → ℝ) (r d : ℝ) := ∀ a b, dist a b ≤ r → x a - x b ≤ d

private def Gain (x y : ℝ → ℝ) :=
  ∃ A ≥ 0, ∃ R > 0, ∀ r : ℝ, 0 ≤ r → r ≤ R → ∀ d : ℝ, 0 ≤ d →
    Osc y r d → Osc x r (A*r+d/2)

private lemma product_modulus {B C r d : ℝ} (hf : ∀ t, 0 < f t) (hc : 0 ≤ C)
    (h : RelativeLip f C) (hb : 0 ≤ B) (h₁ : ∀ t, 1 ≤ g t)
    (h₂ : ∀ t, g t ≤ B) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hg : Osc g r d) : Modulus (fun t => f t * g t) r (d + C*B*r) := by
  intro s t hst
  have h₀ : f s ≤ f s*g s := le_mul_of_one_le_right (hf s).le (h₁ s)
  have a := mul_le_mul_of_nonneg_left (hg s t hst) (hf s).le
  have b := mul_le_mul ((h s t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst hc) (hf s).le)) (h₂ t)
    (zero_le_one.trans (h₁ t)) (by have := hf s; positivity)
  have e := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ d+C*B*r from by positivity)
  linarith only [a,b,e]

private lemma shifted_row (H : BaseRow G q u v) (h : LinRow G q u v x y g)
    (hy : BC y) (hg : BC g) (M : ℝ) :
    conv G (fun t => power q v t * (M+(q*y t+g t))) = fun t => u t * (M+x t) := by
  have hf := (H.src.pow H.deg).bdd
  have hj := hf.mul (((BC.const q).mul hy).add hg)
  obtain ⟨B,hB⟩ := hf.bound
  obtain ⟨C,hC⟩ := hj.bound
  funext t
  have he : u t * x t = conv G (fun t => power q v t * (q*y t + g t)) t := congrFun h t
  rw [mul_add,he,congrFun H.eq t,conv,conv,conv,← integral_mul_const]
  rw [← integral_add ((bounded_remainder H.int hf.cont hB t).mul_const M)
    (bounded_remainder H.int hj.cont hC t)]
  exact integral_congr_ae (.of_forall fun z => by simp only [power]; ring)

private lemma row_gain (H : BaseRow G q u v) (h : LinRow G q u v x y g)
    (hx : BC x) (hy : BC y) (hg : SmoothB (k+1) g) : Gain x y := by
  obtain ⟨L,hl⟩ := hg.lip
  let f := power q v
  have F := H.src.pow H.deg
  have hq := H.deg
  obtain ⟨D,hD,dD⟩ := hx.posBound
  obtain ⟨E,hE,dE⟩ := (((BC.const q).mul hy).add hg.base).posBound
  let M := 1+D+E
  let B := M+D+E
  let W := fun t => M+(q*y t+g t)
  have hB : 0 < B := by unfold B M; positivity
  have hw (t) : 1 ≤ W t ∧ W t ≤ B := by
    have e : |q*y t+g t| ≤ E := dE t
    unfold W B M
    constructor <;> linarith [abs_le.mp e]
  have ho (t) : 0 ≤ M+x t ∧ M+x t ≤ B := by
    have e : |x t| ≤ D := dD t
    unfold B M
    constructor <;> linarith [abs_le.mp e]
  obtain ⟨A,hA,ha⟩ := F.win
  have hw' : WindowRatio (fun t => f t * W t) := by
    refine ⟨A*B,mul_pos hA hB,fun s t hst => ?_⟩
    have hs : 0 < f s := F.pos s
    have h₁ := mul_le_mul (ha s t hst) (hw t).2 (zero_le_one.trans (hw t).1)
      (mul_pos hA hs).le
    have h₂ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs.le (hw s).1) (mul_pos hA hB).le
    unfold f at *
    linarith only [h₁,h₂]
  have hF := F.bdd.mul ((BC.const M).add (((BC.const q).mul hy).add hg.base))
  obtain ⟨D',hd'⟩ := hF.bound
  obtain ⟨C,hC,R,hR,hcost⟩ := lag_cost (f := fun t => f t * W t)
    H.int H.pos H.sep hF.cont (fun t => mul_pos (F.pos t)
      (zero_lt_one.trans_le (hw t).1)) hd' hw' (mul_pos hq hB)
  obtain ⟨a,ha',hrel⟩ := F.rel
  obtain ⟨b,hb,hout⟩ := H.out.rel
  obtain ⟨c,hc,hwin⟩ := H.out.win
  let P := (C+((L:ℝ)+a*B)/(2*(q*B)))*B + b*c*B
  refine ⟨P,by unfold P; positivity,min R 1,lt_min hR one_pos,?_⟩
  intro r hr hs d hd hm s t hst
  have hwOsc : Osc W r (q*d+L*r) := by
    intro i j hij
    have e : g i - g j ≤ L*r := (le_abs_self _).trans ((hl.dist_le_mul i j).trans
      (mul_le_mul_of_nonneg_left hij L.coe_nonneg))
    unfold W
    linarith only [e,mul_le_mul_of_nonneg_left (hm i j hij) hq.le]
  have hmod := product_modulus F.pos ha' hrel hB.le (fun i => (hw i).1)
    (fun i => (hw i).2) hr (by positivity) hwOsc
  let T := C*r + (q*d+L*r+a*B*r)/(2*(q*B))
  have hi : u s*(M+x s) - u t*(M+x t) ≤ T * (u s*(M+x s)) := by
    have e := hcost r hr (le_min_iff.mp hs).1 _ (by positivity) hmod s t hst
    rw [show conv G (fun t => f t * W t) = _ from shifted_row H h hy hg.base M] at e
    exact e
  have h₀ := H.out.pos s
  have h₁ := hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ho s).2 h₀.le) (show 0 ≤ T from by unfold T; positivity))
  have h₂ : u t - u s ≤ b*r*(c*u s) := (hout t s).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hst) hb)
      (hwin s t ((dist_comm _ _).trans_le (hst.trans (le_min_iff.mp hs).2)))
      (H.out.pos _).le (by positivity))
  have h₃ := mul_le_mul h₂ (ho t).2 (ho t).1 (by positivity)
  apply le_of_mul_le_mul_left _ h₀
  have h₄ : (P*r+d/2)*u s = T * (u s*B) + b*r*(c*u s)*B := by
    unfold P T
    field_simp
    ring
  rw [mul_comm (u s) (P*r+d/2),h₄]
  linarith only [h₁,h₃]


private lemma paired_lip (hx : BC x) (hy : BC y) (H : Gain x y) (J : Gain y x) :
    ∃ L, LipschitzWith L x := by
  obtain ⟨A,hA,a,ha,hl⟩ := H
  obtain ⟨B,hB,b,hb,hr⟩ := J
  obtain ⟨U,hU,hx'⟩ := hx.posBound
  obtain ⟨V,hV,hy'⟩ := hy.posBound
  let C := A+B
  let R := min a b
  have hR : 0 < R := lt_min ha hb
  have hC : 0 ≤ C := add_nonneg hA hB
  have coarse (s t) : x s - x t ≤ 2*U := by
    have hs : |x s| ≤ U := hx' s
    have ht : |x t| ≤ U := hx' t
    linarith [abs_le.mp hs,abs_le.mp ht]
  have fine (r) (hn : 0 ≤ r) (hs : r ≤ R) : Osc x r (2*C*r) := by
    let D := {d : ℝ | 0 ≤ d ∧ Osc x r d ∧ Osc y r d}
    have hD : D.Nonempty := by
      refine ⟨2*U+2*V,by positivity,fun s t _ => (coarse s t).trans (by linarith),?_⟩
      intro s t _
      have h₁ : |y s| ≤ V := hy' s
      have h₂ : |y t| ≤ V := hy' t
      linarith [abs_le.mp h₁,abs_le.mp h₂]
    let d := sInf D
    have hd : 0 ≤ d := le_csInf hD (fun _ h => h.1)
    have hi : d ∈ D := ⟨hd,fun s t h => le_csInf hD fun _ u => u.2.1 s t h,
      fun s t h => le_csInf hD fun _ u => u.2.2 s t h⟩
    have hj : C*r+d/2 ∈ D := by
      refine ⟨by positivity,fun s t h => ?_,fun s t h => ?_⟩
      · exact (hl _ hn (le_min_iff.mp hs).1 d hd hi.2.2 s t h).trans
          (by unfold C; nlinarith only [mul_nonneg hB hn])
      · exact (hr _ hn (le_min_iff.mp hs).2 d hd hi.2.1 s t h).trans
          (by unfold C; nlinarith only [mul_nonneg hA hn])
    have he : d ≤ C*r+d/2 := csInf_le (show BddBelow D from ⟨0,fun _ h => h.1⟩) hj
    exact fun s t h => (hi.2.1 s t h).trans (by linarith)
  let L := max (2*C) (2*U/R)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L.toNNReal,LipschitzWith.of_le_add_mul' L fun s t => ?_⟩
  change x s ≤ x t + L * dist s t
  rcases le_total (dist s t) R with h|h
  · have w := (fine _ dist_nonneg h s t le_rfl).trans
      (mul_le_mul_of_nonneg_right (show 2*C ≤ L from le_max_left _ _) dist_nonneg)
    linarith
  · have w := mul_le_mul (show 2*U/R ≤ L from le_max_right _ _) h hR.le hL
    rw [div_mul_cancel₀ _ hR.ne'] at w
    linarith [coarse s t]

private lemma conv_c1 (hi : Integrable G) (hf : BC f) {L : ℝ≥0}
    (hl : LipschitzWith L f) :
    ContDiff ℝ 1 (conv G f) ∧ deriv (conv G f) = conv G (deriv f) := by
  have eq (f : ℝ → ℝ) : lag G f = conv G f := funext (MovingPlanes.lag_swap G f)
  rw [← eq,← eq]
  exact MovingPlanes.lag_C1 hi hf.mem hl

private lemma score_formula (h : PositiveLine u) (t : ℝ) :
    u t * score u t = deriv u t := by
  rw [score,mul_div_cancel₀ _ (h.pos t).ne']

private lemma pow_deriv (h : PositiveLine u) (q : ℝ) (t : ℝ) :
    deriv (power q u) t = u t ^ q * (q * score u t) := by
  have he := ((h.c1.differentiable one_ne_zero t).hasDerivAt.rpow_const
    (p := q) (Or.inl (h.pos t).ne')).deriv
  unfold power score
  rw [he,Real.rpow_sub_one (h.pos t).ne']
  ring

private lemma BaseRow.score_eq (h : BaseRow G q u v) :
    LinRow G q u v (score u) (score v) (fun _ => 0) := by
  have F := h.src.pow h.deg
  obtain ⟨_,hl⟩ := F.lip
  have e := (conv_c1 h.int F.bdd hl).2
  rw [← h.eq] at e
  unfold LinRow
  simp_rw [score_formula h.out,add_zero]
  rw [e,show deriv (power q v) = _ from funext (pow_deriv h.src q)]

private def nextLine (u x : ℝ → ℝ) := fun t => deriv x t + score u t * x t

private def nextTerm (q : ℝ) (v y g : ℝ → ℝ) := fun t =>
  q*score v t*((q-1)*y t + g t) + deriv g t

private lemma lift_row (H : BaseRow G q u v) (h : LinRow G q u v x y g)
    (hy : BC y) {L : ℝ≥0} (hL : LipschitzWith L y) (hg : SmoothB (k+1) g) :
    Differentiable ℝ x ∧ Continuous (deriv x) ∧
    (Differentiable ℝ y → LinRow G q u v (nextLine u x) (nextLine v y) (nextTerm q v y g)) := by
  have F := H.src.pow H.deg
  let w := fun t => q*y t + g t
  let z := fun t => v t ^ q * w t
  obtain ⟨M,hM⟩ := hg.lip
  have hw : BC w := ((BC.const q).mul hy).add hg.base
  obtain ⟨L',hl'⟩ := prod_lip (BC.const q) hy (LipschitzWith.const q) hL
  have hw' : LipschitzWith (L' + M) w := hl'.add hM
  obtain ⟨_,h₁⟩ := F.lip
  obtain ⟨_,h₂⟩ := prod_lip F.bdd hw h₁ hw'
  obtain ⟨hc,he⟩ := conv_c1 H.int (F.bdd.mul hw) h₂
  have hux : (fun t => u t*x t) = conv G z := h
  change ContDiff ℝ 1 (conv G z) at hc
  change deriv (conv G z) = conv G (deriv z) at he
  rw [← hux] at hc he
  have hd : ContDiff ℝ 1 x := by
    have ex : x = fun t => (u t*x t) / u t :=
      funext fun t => (mul_div_cancel_left₀ _ (H.out.pos t).ne').symm
    exact ex.symm ▸ (show ContDiff ℝ 1 (fun t => (u t*x t) / u t) from
      hc.div H.out.c1 fun t => (H.out.pos t).ne')
  have dx := hd.differentiable one_ne_zero
  refine ⟨dx,hd.continuous_deriv le_rfl,fun dy => ?_⟩
  have E : deriv (fun t => u t*x t) = fun t => u t * nextLine u x t := by
    funext t
    refine (deriv_mul (H.out.c1.differentiable one_ne_zero t) (dx t)).trans ?_
    rw [nextLine,mul_add,← mul_assoc,score_formula H.out]
    ring
  have D : deriv z = fun t => v t ^ q * (q * nextLine v y t + nextTerm q v y g t) := by
    rw [SmoothB] at hg
    funext t
    change deriv (fun s => power q v s * (q*y s+g s)) t = _
    have hr := ((F.c1.differentiable one_ne_zero t).hasDerivAt.mul
      (((dy t).hasDerivAt.const_mul q).add (hg.2.1 t).hasDerivAt)).deriv
    refine hr.trans ?_
    rw [pow_deriv H.src,Pi.add_apply]
    unfold power nextLine nextTerm
    ring
  rw [E,D] at he
  exact he

private lemma next_bc (h : PositiveLine u) (hx : BC x) (hc : Continuous (deriv x))
    {L : ℝ≥0} (hl : LipschitzWith L x) : BC (nextLine u x) :=
  (show BC (deriv x) from ⟨hc,L,fun _ => norm_deriv_le_of_lipschitz hl⟩).add
    (h.score_bc.mul hx)

private lemma next_smooth (h : SmoothB k (score v)) (hy : SmoothB k y)
    (hg : SmoothB (k+1) g) (q : ℝ) : SmoothB k (nextTerm q v y g) := by
  have h₀ := hg.down
  rw [SmoothB] at hg
  exact (((SmoothB.const k q).mul h).mul (((SmoothB.const k (q-1)).mul hy).add h₀)).add hg.2.2

private lemma previous_smooth (h : SmoothB k (score u)) (hx : SmoothB k x)
    (hd : Differentiable ℝ x) (hn : SmoothB k (nextLine u x)) : SmoothB (k+1) x := by
  rw [SmoothB]
  exact ⟨hx.base,hd,by simpa only [nextLine,add_sub_cancel_right] using hn.sub (h.mul hx)⟩

private def Bootstrap (G K : ℝ → ℝ) (p q : ℝ) (u v : ℝ → ℝ) (k : ℕ) :=
  ∀ {x y f g : ℝ → ℝ}, BC x → BC y → SmoothB k f → SmoothB k g →
    LinRow G q u v x y f → LinRow K p v u y x g → SmoothB k x ∧ SmoothB k y

private lemma bootstrap (H : BaseRow G q u v) (J : BaseRow K p v u) (k : ℕ) :
    Bootstrap G K p q u v k := by
  induction k with
  | zero => exact fun hx hy _ _ _ _ => ⟨hx,hy⟩
  | succ k ih =>
    intro x y f g hx hy hf hg h j
    obtain ⟨hu,hv⟩ := ih H.out.score_bc H.src.score_bc (SmoothB.const _ _) (SmoothB.const _ _)
      H.score_eq J.score_eq
    obtain ⟨a,b⟩ := ih hx hy hf.down hg.down h j
    have r := row_gain H h hx hy hf
    have s := row_gain J j hy hx hg
    obtain ⟨_,lx⟩ := paired_lip hx hy r s
    obtain ⟨_,ly⟩ := paired_lip hy hx s r
    obtain ⟨dx,cx,L⟩ := lift_row H h hy ly hf
    obtain ⟨dy,cy,R⟩ := lift_row J j hx lx hg
    obtain ⟨c,d⟩ := ih (next_bc H.out hx cx lx) (next_bc H.src hy cy ly)
      (next_smooth hv b hf q) (next_smooth hu a hg p) (L dy) (R dx)
    exact ⟨previous_smooth hu a dx c,previous_smooth hv b dy d⟩

private lemma line_smooth (H : BaseRow G q u v) (J : BaseRow K p v u) :
    ContDiff ℝ ∞ u := by
  have hs (k : ℕ) : ContDiff ℝ k (score u) :=
    ((bootstrap H J k) H.out.score_bc H.src.score_bc (SmoothB.const _ _) (SmoothB.const _ _)
      H.score_eq J.score_eq).1.smooth
  apply contDiff_infty.mpr
  intro k
  induction k with
  | zero => simpa using H.out.bdd.cont
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨H.out.c1.differentiable one_ne_zero,by simp,?_⟩
    rw [← show (fun t => u t * score u t) = deriv u from funext (score_formula H.out)]
    exact ih.mul (hs k)


open MovingPlanes (sphericalLag sphericalLag_nonneg sphericalLag_separated radial_row
  logRay ray RadialStrict Window)
open UnweightedCentering
open Real (exp log exp_log exp_mul rpow_add rpow_zero)
open Papers.arxiv_2607_05922

private lemma profile_control (hp : 0 < p) (h : ProfileFacts p u) :
    MemLp (power p u) ∞ volume := by
  obtain ⟨a,b,_,_,_,_,c,_,_,d,j⟩ := h
  have r : Regular p u := ⟨a,c.differentiable one_ne_zero,b,d,j⟩
  exact BC.mem ⟨(r.power_diff p).continuous,r.source_bdd hp⟩

private lemma profile_line {A B : ℝ} (h : ProfileFacts p u) (hv : ∀ x, 0 < v x)
    (w : Window u f) (ha : 0 ≤ A) (hb : 0 ≤ B) (a : MovingPlanes.Improves u v A)
    (b : MovingPlanes.Improves v u B) : PositiveLine u := by
  obtain ⟨p₀,bu,cu,_,_,_,du,_⟩ := h
  obtain ⟨C,hC,hw,_⟩ := w
  exact ⟨p₀,du,⟨cu.continuous,bu⟩,
    ⟨C+1,by positivity,fun s t hst => (hw s t ((dist_comm _ _).trans_le hst)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (p₀ _).le)⟩,
    2*(A+B)+1,by positivity,MovingPlanes.rel_of_improves p₀ hv ha hb a b⟩

private lemma smooth_pair (a : ProfileFacts p u) (b : ProfileFacts q v)
    (hp : 0 < p) (hq : 0 < q)
    (i : Integrable G) (j : Integrable K) (nn : ∀ z, 0 ≤ G z) (nn' : ∀ z, 0 ≤ K z)
    (gp : ∀ᵐ z, 0 < G z) (kp : ∀ᵐ z, 0 < K z) (gc : Separated G) (kc : Separated K)
    (w : Window u (power q v)) (w' : Window v (power p u))
    (e : u = lag G (power q v)) (d : v = lag K (power p u)) :
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v := by
  have hi := a.2.2.2.2.2.2.2.2.2.1
  have hj := b.2.2.2.2.2.2.2.2.2.1
  obtain ⟨A,ha,hA⟩ := MovingPlanes.improve_row i nn gc a.1 b.1 hq hj (profile_control hq b) w e
  obtain ⟨B,hb,hB⟩ := MovingPlanes.improve_row j nn' kc b.1 a.1 hp hi (profile_control hp a) w' d
  have U := profile_line a b.1 w ha hb hA hB
  have V := profile_line b a.1 w' hb ha hB hA
  have H : BaseRow G q u v :=
    ⟨V,U,hq,i,gp,gc,e.trans (funext (MovingPlanes.lag_swap _ _))⟩
  have J : BaseRow K p v u :=
    ⟨U,V,hp,j,kp,kc,d.trans (funext (MovingPlanes.lag_swap _ _))⟩
  exact ⟨line_smooth H J,line_smooth J H⟩

private theorem off_origin_smooth {a : ℝ} {U : Space n → ℝ} (hu : ContDiff ℝ ∞ u)
    (he : ∀ x, x ≠ 0 → U x = ‖x‖ ^ (-a) * u (log ‖x‖)) :
    ContDiffOn ℝ ∞ U {0}ᶜ := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hh : ContDiffAt ℝ ∞ (fun y : Space n => log ‖y‖) x :=
    (contDiffAt_norm ℝ hx').log (norm_ne_zero_iff.mpr hx')
  have hc : ContDiffAt ℝ ∞ (fun y => ‖y‖ ^ (-a) * u (log ‖y‖)) x :=
    (Scout3.contDiffAt_norm_rpow_of_ne (-a) hx').mul (hu.contDiffAt.comp x hh)
  refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [continuousAt_id.eventually_ne (show id x ≠ (0 : Space n) from hx')] with y hy
  exact he y hy

private lemma unroll_smooth {e : Space n} {a : ℝ} {U : Space n → ℝ}
    (he : ‖e‖ = 1) (hr : RadialStrict U)
    (hd : ContDiff ℝ ∞ (logRay a e U)) : ContDiffOn ℝ ∞ U {0}ᶜ := by
  refine off_origin_smooth (a := a) hd (fun x hx => ?_)
  have hp := norm_pos_iff.mpr hx
  have h : U (‖x‖ • e) = U x := hr.1 (by simp [norm_smul, he])
  unfold logRay Secant.cylinder ray
  rw [exp_log hp, h, mul_comm a, exp_mul, exp_log hp, ← mul_assoc, ← rpow_add hp,
    neg_add_cancel, rpow_zero, one_mul]

private lemma centered_smooth (E : Exponents n) (S : CenteredSolution E) :
    ContDiffOn ℝ ∞ S.U {0}ᶜ ∧ ContDiffOn ℝ ∞ S.V {0}ᶜ := by
  have ha := E.admissible
  have h : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b := Riesz.steinWeiss ha
  have hl := sub_pos.mpr ha.subdim
  have hn := sub_lt_self (n:ℝ) ha.order
  have hdim : 0 < n := by exact_mod_cast hl.trans hn
  let : NeZero n := ⟨hdim.ne'⟩
  let e := SecantSpectrum.standardPole n
  have he : ‖e‖ = 1 := SecantSpectrum.standardPole_unit hdim
  have hur := S.physU.2.1
  have hvr := S.physV.2.1
  have hu := (S.physU.2.2.2.2.2 e he).2.2.2
  have hv := (S.physV.2.2.2.2.2 e he).2.2.2
  have hsq : (n:ℝ)-E.b = E.b*E.Q := by linarith [h.bQ,h.sum]
  have hsp : (n:ℝ)-E.a = E.a*E.P := by linarith [h.aP,h.sum]
  obtain ⟨w,eq⟩ := radial_row he hl hn h.A_pos h.B_pos ha.right h.Q_pos h.sumAB hsq
    S.regU S.regV hvr S.rowU
  obtain ⟨w',eq'⟩ := radial_row he hl hn h.B_pos h.A_pos ha.left h.P_pos
    (by linarith [h.sumAB]) hsp S.regV S.regU hur S.rowV
  have pos (A B : ℝ) : ∀ᵐ z, 0 < sphericalLag ((n:ℝ)-E.α) A B e z :=
    (volume.ae_ne (0:ℝ)).mono fun _ hz =>
      Unconditional.sphericalLag_pos_of_ne hdim he hl hz
  obtain ⟨a,b⟩ := smooth_pair hu hv h.P_pos h.Q_pos
    (spherical_subcritical he hl hn h.A_pos h.B_pos)
    (spherical_subcritical he hl hn h.B_pos h.A_pos)
    (sphericalLag_nonneg _ _ _ _) (sphericalLag_nonneg _ _ _ _) (pos _ _) (pos _ _)
    (sphericalLag_separated he hl h.A_pos.le h.B_pos.le)
    (sphericalLag_separated he hl h.B_pos.le h.A_pos.le) w w' eq eq'
  exact ⟨unroll_smooth he hur a,unroll_smooth he hvr b⟩

end Spatial

section Potentials
open PureBare Unconditional
open private Frame Frame.S Frame.c Frame.w Frame.hu Frame.hv chooseFrame
  from HlsLean.Foundations.Theorem2FullSpectrum

private lemma canonical_row {U V W : RF n} {α β γ Q : ℝ}
    (h : MovingPlanes.Row ((n:ℝ)-α) β γ Q U V) (he : W =ᵐ[volume] V)
    (x : X n) (hx : x ≠ 0) :
    (∫ y, swKernel n α β γ x y * W y ^ Q) = U x := by
  rw [h x hx,MovingPlanes.X,← integral_const_mul]
  refine integral_congr_ae (he.mono fun y hy => ?_)
  dsimp only
  unfold swKernel OddReflection.riesz MovingPlanes.source
  rw [hy,show -((n:ℝ)-α) = -(n:ℝ)+α by ring]
  ring

private theorem at_origin {U : RF n} (h : RadAt 0 U) :
    ∀ᵐ x, U (x+(0:X n)) = U (-x+0) := by
  obtain ⟨g,_,he⟩ := h
  filter_upwards [he,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he] with x a b
  simp only [add_zero,a,b,sub_zero,norm_neg]

/-- The integral representatives of a positive finite-energy radial solution
are smooth off the pole. In the weighted case no radiality is needed. For a
pointwise solution the same conclusion holds for the given representatives. -/
theorem pure_prop3_spatial_smoothness (e : BareExponents n) (U V : RF n)
    (h : IsBarePotentialSystem e U V)
    (hc : 0 < e.β + e.γ ∨ RadAt 0 U ∨ RadAt 0 V) :
    let A : RF n := fun x => ∫ y, swKernel n e.α e.β e.γ x y * V y ^ e.Q
    let B : RF n := fun x => ∫ y, swKernel n e.α e.γ e.β x y * U y ^ e.P
    U =ᵐ[volume] A ∧ V =ᵐ[volume] B ∧
    ContDiffOn ℝ ∞ A {0}ᶜ ∧ ContDiffOn ℝ ∞ B {0}ᶜ ∧
    (∀ x, x ≠ 0 → 0 < A x ∧ 0 < B x) ∧
    ((∀ x, x ≠ 0 → U x = A x ∧ V x = B x) →
      ContDiffOn ℝ ∞ U {0}ᶜ ∧ ContDiffOn ℝ ∞ V {0}ᶜ) := by
  intro A B
  obtain ⟨W⟩ := chooseFrame (toBare e) (U := U) (V := V) h
  let S := Frame.S W
  have hU := Frame.hu W
  have hV := Frame.hv W
  have he : Frame.c W = 0 := by
    rcases hc with hw | hu | hv
    · exact Frame.w W hw
    · exact (center_unique_of_radialStrict hU S.regU S.physU.2.1 (at_origin hu)).symm
    · exact (center_unique_of_radialStrict hV S.regV S.physV.2.1 (at_origin hv)).symm
  simp only [he,add_zero] at hU hV
  have a : EqOn A S.U {0}ᶜ := fun x hx => canonical_row S.rowU hV x hx
  have b : EqOn B S.V {0}ᶜ := fun x hx => canonical_row S.rowV hU x hx
  obtain ⟨su,sv⟩ := centered_smooth _ S
  have da := su.congr a
  have db := sv.congr b
  refine ⟨h.2.2.2.1,h.2.2.2.2,da,db,fun x hx => ?_,fun ht =>
    ⟨da.congr fun _ hx => (ht _ hx).1,db.congr fun _ hx => (ht _ hx).2⟩⟩
  rw [a hx,b hx]
  exact ⟨S.regU.pos x hx,S.regV.pos x hx⟩

end Potentials

end HlsLean.ParityPolish
end

/-! ### Verification of the entire leaf

Check the dependencies of every declaration, including generated helpers.
For statements traverse all implicit arguments, the types of external
constants and the definitions in the pure dictionary, including projections
and inductive data. No proof from this leaf may appear in a public type. -/

open Lean Elab Command in
set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ns := `HlsLean.ParityPolish
  let dictionary := `HlsLean.PureBareDefinitions
  let expected : Array Name := #[
    `HlsLean.ParityPolish.pure_rem_2_dual_mixed_bound,
    `HlsLean.ParityPolish.pure_section6_fixed_phase_product,
    `HlsLean.ParityPolish.pure_section6_dual_mixed_and_fixed_phase,
    `HlsLean.ParityPolish.pure_theorem_3ii_strong_varying_Lp,
    `HlsLean.ParityPolish.pure_theorem_1_exact_biimplication,
    `HlsLean.ParityPolish.pure_theorem_6_contDiffOn_open,
    `HlsLean.ParityPolish.pure_prop3_spatial_smoothness
  ]
  let mut localCount : Nat := 0
  let mut roots : Array Name := #[]
  let mut publicCount : Nat := 0
  for (name, ci) in env.constants.map₂ do
    localCount := localCount + 1
    if let .axiomInfo _ := ci then throwError "Local postulate {name}"
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "Unexpected dependency {dep} in {name}"
    if ns.isPrefixOf name && !name.isInternal then
      unless expected.contains name do throwError "Unexpected export {name}"
      let .thmInfo thm := ci | throwError "Non-theorem export {name}"
      roots := roots ++ thm.type.getUsedConstants
      publicCount := publicCount + 1
      logInfo m!"{name}    Lean.collectAxioms = {deps}"
  unless publicCount == expected.size do throwError "Missing public theorems"
  let mut seen : Std.HashSet Name := {}
  let mut pureCount : Nat := 0
  let mut pending := roots
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | throwError "Local reference {name}"
    let m := env.header.moduleNames[i.toNat]!
    let some ci := env.find? name | throwError "Unknown constant {name}"
    pending := pending ++ ci.type.getUsedConstants
    if m == dictionary then
      pureCount := pureCount + 1
      if let some v := ci.value? (allowOpaque := true) then
        pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo ind =>
        pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
        if isStructure env ind.name then
          for field in getStructureFields env ind.name do
            let some proj := getProjFnForField? env ind.name field
              | throwError "Missing projection {ind.name}.{field}"
            pending := pending.push proj
      | .ctorInfo c => pending := pending.push c.induct
      | .recInfo r =>
        pending := pending ++ r.all.toArray
        for rule in r.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
      | _ => pure ()
    else
      unless (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m do
        throwError "Unexpected statement origin {m} / {name}"
  logInfo m!"ParityPolish checked {publicCount} public results and {localCount} local declarations. Recursive type closure {seen.size} constants, including {pureCount} pure symbols. No local postulates or foreign references."
