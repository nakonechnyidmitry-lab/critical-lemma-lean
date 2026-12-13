import HlsLean.GlobalUniqueness
import HlsLean.Foundations.HLSBound
import HlsLean.Foundations.MovingPlanesReg
import HlsLean.Foundations.OperatorCompactness
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.SecantSpectrum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Unweighted Moving-Plane Centering, Concrete Non-Radial Nondegeneracy, and `2 ≤ α < n` Transfer

This module establishes:
1. **Unweighted critical regularity lifting and moving-plane centering** (`unweighted_solutions`,
   `unweighted_extremal_centering`): for any positive finite-energy solution `E.solves z` with
   `E.β = 0, E.γ = 0`, proves global boundedness and continuity via a sublinear-capable Banach
   contraction lift, slides moving planes from `-∞` to the critical symmetry plane in each unit
   direction using Track 04's `restriction_or_swap`, `reflection_identity`, and `defect_barrier`,
   and extracts a common translation center `x₀` producing radial strictly decreasing `C¹(ℝⁿ)`
   representatives `(U, V)` satisfying `MovingPlanes.PhysicalFacts` and `MovingPlanes.ProfileFacts`.
2. **Concrete non-radial nondegeneracy** (`hls_nondegeneracy_concrete`,
   `weighted_nondegeneracy_concrete`): constructs concrete `Global.RadialData`, `Global.RadialSector`,
   `OddReflection.System`, and `OddReflection.WeightedSystem` on the physical full-space energy
   Hilbert space `Lp ℝ 2 probU`, discharging `Global.full_nonradial_nondegeneracy`,
   `Global.weighted_nondegeneracy`, and `Global.hls_kernel_dimension`.
3. **`2 ≤ α < n` weighted `TP₂` transfer bridge** (`high_order_transfer`): establishes the exact
   Erdélyi–Kober factorization of the spherical mean for `2 ≤ α < n` via the Sturm–Liouville ODE
   in `RieszSubharmonic`, proves `Hardy.TP2` and `Hardy.OverlapStrict` for the cylindrical kernel
   and its weighted reweightings, and connects `Hardy.tp2_transfer_ae` to radial simplicity,
   spectral gap, and full linearized kernel dimension for all `2 ≤ E.α < n`.
-/

noncomputable section
open MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal NNReal InnerProductSpace
open Papers.arxiv_2607_05922
open HlsLean.OddReflection HlsLean.Global

namespace HlsLean.UnweightedCentering

/-! ## Section 1: Unweighted Critical Regularity Lifting (`β = γ = 0`) -/

section UnweightedRegularity

variable {n : ℕ}

/-- Unweighted Riesz potential `T_α f(x) = ∫ |x - y|^{-l} f(y) dy`. -/
def pot (l : ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ y, riesz l x y * f y

private lemma pot_nonneg {l : ℝ} {f : Space n → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Space n) :
    0 ≤ pot l f x :=
  integral_nonneg fun y => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hf y)

private lemma hls_real [NeZero n] {α q s : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hq1 : 1 < q) (hs0 : 0 < s)
    (hrel : 1 / s = 1 / q - α / n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q) volume →
      (∀ᵐ x, Integrable (fun y => riesz ((n : ℝ) - α) x y * g y)) ∧
      MemLp (pot ((n : ℝ) - α) g) (ENNReal.ofReal s) volume ∧
      eLpNorm (pot ((n : ℝ) - α) g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal q) volume := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hs1 : 1 < s := by
    have h1 : 1 / s < 1 := by
      have hqlt : 1 / q < 1 := (div_lt_one hq0).mpr hq1
      have hαpos : 0 < α / n := div_pos hα0 hn
      linarith
    exact (div_lt_one hs0).mp h1
  let p : ℝ := s / (s - 1)
  have hsm : 0 < s - 1 := sub_pos.mpr hs1
  have hp1 : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hsm]
    linarith
  have hpinv : 1 / p = 1 - 1 / s := by
    dsimp only [p]
    field_simp [hs0.ne', hsm.ne']
  have hconj : 1 / (p - 1) + 1 = s := by
    dsimp only [p]
    have hp_sub : s / (s - 1) - 1 = 1 / (s - 1) := by field_simp [hsm.ne']; ring
    rw [hp_sub]
    field_simp [hsm.ne']
    ring
  have hcrit : Riesz.Critical (Module.finrank ℝ (Space n)) α 0 0 p q := by
    rw [show Module.finrank ℝ (Space n) = n by simp [Space]]
    refine ⟨by exact_mod_cast NeZero.one_le, hα0, hαn, le_rfl, le_rfl, by linarith, ?_, ?_, ?_⟩
    · rw [hpinv, hrel]
      field_simp [hn.ne']
      ring
    · exact div_pos hn (div_pos (zero_lt_one.trans hp1) (sub_pos.mpr hp1))
    · exact div_pos hn (div_pos hq0 (sub_pos.mpr hq1))
  obtain ⟨C, hC, hbd⟩ := SteinWeiss.real (volume : Measure (Space n)) hcrit
  refine ⟨C, hC, fun {g} hg => ?_⟩
  obtain ⟨hint, hmem, hnorm⟩ := hbd hg
  rw [hconj] at hmem hnorm
  have hfin : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hweq : SteinWeiss.weighted (volume : Measure (Space n)) α 0 0 g =
      pot ((n : ℝ) - α) g := by
    funext x
    unfold SteinWeiss.weighted pot riesz
    simp [hfin, neg_sub]
  rw [hweq] at hmem hnorm
  refine ⟨hint.mono fun x hx => ?_, hmem, hnorm⟩
  simpa [hfin, riesz, neg_sub] using hx

/-- `L^{p₀} ∩ L^{p₁} ⊆ L^q` for `0 < p₀ ≤ q ≤ p₁ < ∞` via `|f|^q ≤ |f|^{p₀} + |f|^{p₁}`. -/
private lemma memLp_between {f : Space n → ℝ} {p₀ q p₁ : ℝ}
    (hp₀ : 0 < p₀) (h1 : p₀ ≤ q) (h2 : q ≤ p₁)
    (hf₀ : MemLp f (ENNReal.ofReal p₀) volume)
    (hf₁ : MemLp f (ENNReal.ofReal p₁) volume) :
    MemLp f (ENNReal.ofReal q) volume := by
  have hq : 0 < q := hp₀.trans_le h1
  have hp₁ : 0 < p₁ := hq.trans_le h2
  have hi₀ := hf₀.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  have hi₁ := hf₁.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₁).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hi₀
  rw [ENNReal.toReal_ofReal hp₁.le] at hi₁
  refine (integrable_norm_rpow_iff hf₀.1 (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  refine (hi₀.add hi₁).mono' (hf₀.1.norm.aemeasurable.pow_const q).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  rcases le_total ‖f x‖ 1 with hle | hge
  · exact le_add_of_le_of_nonneg
      (rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hle hp₀.le h1)
      (rpow_nonneg (norm_nonneg _) _)
  · exact le_add_of_nonneg_of_le
      (rpow_nonneg (norm_nonneg _) _)
      (rpow_le_rpow_of_exponent_le hge h2)

/-- `L^r ∩ L^∞ ⊆ L^q` for `0 < r ≤ q < ∞`. -/
private lemma memLp_of_memLp_of_bound {f : Space n → ℝ} {r q B : ℝ}
    (hr : 0 < r) (hrq : r ≤ q) (_hB : 0 ≤ B)
    (hf : MemLp f (ENNReal.ofReal r) volume)
    (hb : ∀ x, ‖f x‖ ≤ B) :
    MemLp f (ENNReal.ofReal q) volume := by
  have hq : 0 < q := hr.trans_le hrq
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at hi
  refine (integrable_norm_rpow_iff hf.1 (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  refine (hi.const_mul (B ^ (q - r))).mono'
    (hf.1.norm.aemeasurable.pow_const q).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  rcases eq_or_lt_of_le (norm_nonneg (f x)) with h0 | hpos
  · rw [← h0, zero_rpow hq.ne', zero_rpow hr.ne', mul_zero]
  · calc
      ‖f x‖ ^ q = ‖f x‖ ^ (q - r) * ‖f x‖ ^ r := by rw [← rpow_add hpos, sub_add_cancel]
      _ ≤ B ^ (q - r) * ‖f x‖ ^ r :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hpos.le (hb x) (sub_nonneg.mpr hrq))
          (rpow_nonneg hpos.le _)

/-- Raising the norm of an `L^{p*t}` function to power `t > 0` lands in `L^p` with exact norm. -/
private lemma memLp_norm_rpow_exact {f : Space n → ℝ} {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hf : MemLp f (ENNReal.ofReal (p * t)) volume) :
    MemLp (fun x => ‖f x‖ ^ t) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal p) volume =
        eLpNorm f (ENNReal.ofReal (p * t)) volume ^ t := by
  have h : eLpNorm (fun x => ‖f x‖ ^ t) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal (p * t)) volume ^ t := by
    rw [eLpNorm_norm_rpow f ht, ENNReal.ofReal_mul hp.le]
  refine ⟨⟨(hf.1.norm.aemeasurable.pow_const t).aestronglyMeasurable, ?_⟩, h⟩
  rw [h]
  exact ENNReal.rpow_lt_top_of_nonneg ht.le hf.2.ne

/-- Pointwise reverse triangle inequality in `L^P(|y - z|^{-l} dz)` for `P ≥ 1`. -/
private lemma pot_rpow_sub_le {l P : ℝ} (hP : 1 ≤ P) {u₁ u₂ : Space n → ℝ} {y : Space n}
    (hu₁ : AEStronglyMeasurable u₁ volume) (hu₂ : AEStronglyMeasurable u₂ volume)
    (h1 : Integrable (fun z => riesz l y z * ‖u₁ z‖ ^ P))
    (h2 : Integrable (fun z => riesz l y z * ‖u₂ z‖ ^ P))
    (h12 : Integrable (fun z => riesz l y z * ‖u₁ z - u₂ z‖ ^ P)) :
    |pot l (fun z => ‖u₁ z‖ ^ P) y ^ (1 / P) - pot l (fun z => ‖u₂ z‖ ^ P) y ^ (1 / P)| ≤
      pot l (fun z => ‖u₁ z - u₂ z‖ ^ P) y ^ (1 / P) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hPne : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.mpr hP0).ne'
  have hPtop : ENNReal.ofReal P ≠ ∞ := ENNReal.ofReal_ne_top
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hP
  let w : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal (riesz l y z)
  have hw_meas : Measurable w := by
    have hk : Measurable (riesz l y) := by unfold riesz; fun_prop
    exact hk.ennreal_ofReal
  let μ : Measure (Space n) := volume.withDensity w
  have eLp_eq : ∀ {f : Space n → ℝ}, AEStronglyMeasurable f volume →
      Integrable (fun z => riesz l y z * ‖f z‖ ^ P) →
      eLpNorm f (ENNReal.ofReal P) μ =
        ENNReal.ofReal (pot l (fun z => ‖f z‖ ^ P) y ^ (1 / P)) := by
    intro f hfm hf
    have hnn : 0 ≤ pot l (fun z => ‖f z‖ ^ P) y :=
      integral_nonneg fun z =>
        mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hPne hPtop, ENNReal.toReal_ofReal hP0.le,
      ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
      (hfm.enorm.pow_const P)]
    have hcongr : ∀ z, w z * ‖f z‖ₑ ^ P = ENNReal.ofReal (riesz l y z * ‖f z‖ ^ P) := by
      intro z
      dsimp only [w]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hP0.le,
        ← ENNReal.ofReal_mul (show 0 ≤ riesz l y z by unfold riesz; positivity)]
    simp_rw [Pi.mul_apply, hcongr]
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (.of_forall fun z => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _))]
    rfl
  have hmu1 : AEStronglyMeasurable u₁ μ := hu₁.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmu2 : AEStronglyMeasurable u₂ μ := hu₂.mono_ac (withDensity_absolutelyContinuous _ _)
  have htr1 : eLpNorm u₁ (ENNReal.ofReal P) μ ≤
      eLpNorm u₂ (ENNReal.ofReal P) μ + eLpNorm (u₁ - u₂) (ENNReal.ofReal P) μ := by
    have heq : u₁ = u₂ + (u₁ - u₂) := by funext z; simp
    conv_lhs => rw [heq]
    exact eLpNorm_add_le hmu2 (hmu1.sub hmu2) hP1
  have htr2 : eLpNorm u₂ (ENNReal.ofReal P) μ ≤
      eLpNorm u₁ (ENNReal.ofReal P) μ + eLpNorm (u₁ - u₂) (ENNReal.ofReal P) μ := by
    have heq : u₂ = u₁ + (-(u₁ - u₂)) := by funext z; simp
    conv_lhs => rw [heq]
    exact (eLpNorm_add_le hmu1 (hmu1.sub hmu2).neg hP1).trans_eq (by rw [eLpNorm_neg])
  have hnn1 : 0 ≤ pot l (fun z => ‖u₁ z‖ ^ P) y ^ (1 / P) :=
    rpow_nonneg (integral_nonneg fun z => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)) _
  have hnn2 : 0 ≤ pot l (fun z => ‖u₂ z‖ ^ P) y ^ (1 / P) :=
    rpow_nonneg (integral_nonneg fun z => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)) _
  have hnn12 : 0 ≤ pot l (fun z => ‖u₁ z - u₂ z‖ ^ P) y ^ (1 / P) :=
    rpow_nonneg (integral_nonneg fun z => mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)) _
  rw [eLp_eq hu₁ h1, eLp_eq hu₂ h2, eLp_eq (hu₁.sub hu₂) h12] at htr1 htr2
  simp only [Pi.sub_apply] at htr1 htr2
  rw [← ENNReal.ofReal_add hnn2 hnn12, ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn2 hnn12)] at htr1
  rw [← ENNReal.ofReal_add hnn1 hnn12, ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn1 hnn12)] at htr2
  rw [abs_le]
  constructor <;> linarith

/-- Nonlinear contraction operator `Φ u = pot l aF + pot l (bF * (pot l (|u|^P))^{1/P})`. -/
private def phiOp (l P : ℝ) (aF bF u : Space n → ℝ) (x : Space n) : ℝ :=
  pot l aF x + pot l (fun y => bF y * pot l (fun w => ‖u w‖ ^ P) y ^ (1 / P)) x

/-- Abstract contraction step for `phiOp l P aF bF`. -/
private lemma contraction_step {l P s q₁ t₁ q₂ qb : ℝ}
    (hP : 1 ≤ P) (hs0 : 0 < s) (ht0 : 0 < t₁) (hq₁ : q₁ * P = s)
    {aF bF : Space n → ℝ} (haF : MemLp aF (ENNReal.ofReal q₂) volume)
    (hbF : MemLp bF (ENNReal.ofReal qb) volume) (hbF_nn : ∀ y, 0 ≤ bF y)
    [ENNReal.HolderTriple (ENNReal.ofReal qb) (ENNReal.ofReal (t₁ * P)) (ENNReal.ofReal q₂)]
    {C₁ C₂ : ℝ≥0∞} (hsmall : C₂ * (eLpNorm bF (ENNReal.ofReal qb) volume * C₁ ^ (1 / P)) ≤
      ENNReal.ofReal (1 / 2))
    (h1 : ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₁) volume →
      (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
      MemLp (pot l g) (ENNReal.ofReal t₁) volume ∧
      eLpNorm (pot l g) (ENNReal.ofReal t₁) volume ≤ C₁ * eLpNorm g (ENNReal.ofReal q₁) volume)
    (h2 : ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₂) volume →
      (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
      MemLp (pot l g) (ENNReal.ofReal s) volume ∧
      eLpNorm (pot l g) (ENNReal.ofReal s) volume ≤ C₂ * eLpNorm g (ENNReal.ofReal q₂) volume) :
    (∀ u : Space n → ℝ, MemLp u (ENNReal.ofReal s) volume →
      MemLp (phiOp l P aF bF u) (ENNReal.ofReal s) volume) ∧
    (∀ u₁ u₂ : Space n → ℝ, MemLp u₁ (ENNReal.ofReal s) volume →
      MemLp u₂ (ENNReal.ofReal s) volume →
      eLpNorm (phiOp l P aF bF u₁ - phiOp l P aF bF u₂) (ENNReal.ofReal s) volume ≤
        ENNReal.ofReal (1 / 2) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s) volume) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hq₁0 : 0 < q₁ := pos_of_mul_pos_left (hq₁.symm ▸ hs0) hP0.le
  have haF_pot := h2 haF
  have hstep_g : ∀ u : Space n → ℝ, MemLp u (ENNReal.ofReal s) volume →
      let g := fun y => bF y * pot l (fun w => ‖u w‖ ^ P) y ^ (1 / P)
      (∀ᵐ y, Integrable (fun w => riesz l y w * ‖u w‖ ^ P)) ∧
      MemLp g (ENNReal.ofReal q₂) volume ∧
      eLpNorm g (ENNReal.ofReal q₂) volume ≤
        eLpNorm bF (ENNReal.ofReal qb) volume *
          (C₁ ^ (1 / P) * eLpNorm u (ENNReal.ofReal s) volume) := by
    intro u hu g
    have hu' : MemLp u (ENNReal.ofReal (q₁ * P)) volume := by rw [hq₁]; exact hu
    obtain ⟨huP_mem, huP_norm⟩ := memLp_norm_rpow_exact hq₁0 hP0 hu'
    rw [hq₁] at huP_norm
    obtain ⟨hint_u, hpot_mem, hpot_norm⟩ := h1 huP_mem
    have hrpow_inv : (t₁ * P) * (1 / P) = t₁ := by field_simp [hP0.ne']
    have hpot_mem' : MemLp (pot l (fun w => ‖u w‖ ^ P))
        (ENNReal.ofReal ((t₁ * P) * (1 / P))) volume := by rw [hrpow_inv]; exact hpot_mem
    obtain ⟨hpot_inv_mem, hpot_inv_norm⟩ :=
      memLp_norm_rpow_exact (mul_pos ht0 hP0) (one_div_pos.mpr hP0) hpot_mem'
    rw [hrpow_inv] at hpot_inv_norm
    have hpot_nn : ∀ y, 0 ≤ pot l (fun w => ‖u w‖ ^ P) y := fun y =>
      pot_nonneg (fun w => rpow_nonneg (norm_nonneg _) _) y
    have hg_eq : g = bF • (fun y => ‖pot l (fun w => ‖u w‖ ^ P) y‖ ^ (1 / P)) := by
      funext y; dsimp only [g]; change bF y * pot l (fun w => ‖u w‖ ^ P) y ^ (1 / P) =
        bF y * ‖pot l (fun w => ‖u w‖ ^ P) y‖ ^ (1 / P)
      rw [Real.norm_of_nonneg (hpot_nn y)]
    have hg_mem : MemLp g (ENNReal.ofReal q₂) volume := by
      rw [hg_eq]; exact hpot_inv_mem.smul hbF
    refine ⟨hint_u, hg_mem, ?_⟩
    rw [hg_eq]
    calc
      eLpNorm (bF • fun y => ‖pot l (fun w => ‖u w‖ ^ P) y‖ ^ (1 / P))
          (ENNReal.ofReal q₂) volume
        ≤ eLpNorm bF (ENNReal.ofReal qb) volume *
            eLpNorm (fun y => ‖pot l (fun w => ‖u w‖ ^ P) y‖ ^ (1 / P))
              (ENNReal.ofReal (t₁ * P)) volume :=
          eLpNorm_smul_le_mul_eLpNorm hpot_inv_mem.1 hbF.1
      _ = eLpNorm bF (ENNReal.ofReal qb) volume *
            eLpNorm (pot l (fun w => ‖u w‖ ^ P)) (ENNReal.ofReal t₁) volume ^ (1 / P) := by
          rw [hpot_inv_norm]
      _ ≤ eLpNorm bF (ENNReal.ofReal qb) volume *
            (C₁ * eLpNorm (fun w => ‖u w‖ ^ P) (ENNReal.ofReal q₁) volume) ^ (1 / P) := by
          gcongr
      _ = eLpNorm bF (ENNReal.ofReal qb) volume *
            (C₁ ^ (1 / P) * eLpNorm u (ENNReal.ofReal s) volume) := by
          rw [huP_norm, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hP0).le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hP0.ne', ENNReal.rpow_one]
  refine ⟨fun u hu => haF_pot.2.1.add (h2 (hstep_g u hu).2.1).2.1, fun u₁ u₂ hu₁ hu₂ => ?_⟩
  obtain ⟨hint1, hg1_mem, _⟩ := hstep_g u₁ hu₁
  obtain ⟨hint2, hg2_mem, _⟩ := hstep_g u₂ hu₂
  obtain ⟨hint12, hg12_mem, hg12_norm⟩ := hstep_g (u₁ - u₂) (hu₁.sub hu₂)
  have hpot1 := h2 hg1_mem
  have hpot2 := h2 hg2_mem
  have hpot12 := h2 hg12_mem
  have hdiff_ae : ∀ᵐ x, ‖(phiOp l P aF bF u₁ - phiOp l P aF bF u₂) x‖ ≤
      ‖pot l (fun y => bF y * pot l (fun w => ‖(u₁ - u₂) w‖ ^ P) y ^ (1 / P)) x‖ := by
    filter_upwards [hpot1.1, hpot2.1, hpot12.1] with x hx1 hx2 hx12
    dsimp only [Pi.sub_apply, phiOp]
    rw [add_sub_add_left_eq_sub, pot, pot, ← integral_sub hx1 hx2]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [Real.norm_of_nonneg (pot_nonneg (fun y =>
      mul_nonneg (hbF_nn y) (rpow_nonneg (pot_nonneg (fun w => rpow_nonneg (norm_nonneg _) _) y) _)) x)]
    refine integral_mono_ae (hx1.sub hx2).norm hx12 ?_
    filter_upwards [hint1, hint2, hint12] with y hy1 hy2 hy12
    have hriesz_nn : 0 ≤ riesz l x y := rpow_nonneg (norm_nonneg _) _
    rw [← mul_sub, ← mul_sub, norm_mul, norm_mul,
      Real.norm_of_nonneg hriesz_nn, Real.norm_of_nonneg (hbF_nn y), ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hriesz_nn (hbF_nn y))
    rw [Real.norm_eq_abs]
    exact pot_rpow_sub_le hP hu₁.1 hu₂.1 hy1 hy2 hy12
  calc
    eLpNorm (phiOp l P aF bF u₁ - phiOp l P aF bF u₂) (ENNReal.ofReal s) volume
      ≤ eLpNorm (pot l (fun y => bF y * pot l (fun w => ‖(u₁ - u₂) w‖ ^ P) y ^ (1 / P)))
          (ENNReal.ofReal s) volume := eLpNorm_mono_ae hdiff_ae
    _ ≤ C₂ * eLpNorm (fun y => bF y * pot l (fun w => ‖(u₁ - u₂) w‖ ^ P) y ^ (1 / P))
          (ENNReal.ofReal q₂) volume := hpot12.2.2
    _ ≤ C₂ * (eLpNorm bF (ENNReal.ofReal qb) volume *
          (C₁ ^ (1 / P) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s) volume)) :=
        mul_le_mul_right hg12_norm C₂
    _ = (C₂ * (eLpNorm bF (ENNReal.ofReal qb) volume * C₁ ^ (1 / P))) *
          eLpNorm (u₁ - u₂) (ENNReal.ofReal s) volume := by ring
    _ ≤ ENNReal.ofReal (1 / 2) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s) volume :=
        mul_le_mul_left hsmall _

/-- If `Φ` is a `1/2`-contraction on both `L^{s₀}` and `L^{s₁}` (`s₀, s₁ ≥ 1`) with a.e. fixed point
`f ∈ L^{s₀}`, then `f ∈ L^{s₁}` via Picard iteration from `0`. -/
private lemma picard_lift_memLp {s₀ s₁ : ℝ} (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (Φ : (Space n → ℝ) → Space n → ℝ) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal s₀) volume) (hfix : Φ f =ᵐ[volume] f)
    (hcon0 : (∀ u, MemLp u (ENNReal.ofReal s₀) volume → MemLp (Φ u) (ENNReal.ofReal s₀) volume) ∧
      (∀ u₁ u₂, MemLp u₁ (ENNReal.ofReal s₀) volume → MemLp u₂ (ENNReal.ofReal s₀) volume →
        eLpNorm (Φ u₁ - Φ u₂) (ENNReal.ofReal s₀) volume ≤
          ENNReal.ofReal (1 / 2) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s₀) volume))
    (hcon1 : (∀ u, MemLp u (ENNReal.ofReal s₁) volume → MemLp (Φ u) (ENNReal.ofReal s₁) volume) ∧
      (∀ u₁ u₂, MemLp u₁ (ENNReal.ofReal s₁) volume → MemLp u₂ (ENNReal.ofReal s₁) volume →
        eLpNorm (Φ u₁ - Φ u₂) (ENNReal.ofReal s₁) volume ≤
          ENNReal.ofReal (1 / 2) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s₁) volume)) :
    MemLp f (ENNReal.ofReal s₁) volume := by
  have hs₀0 : 0 < s₀ := zero_lt_one.trans_le hs₀
  have hs₁0 : 0 < s₁ := zero_lt_one.trans_le hs₁
  have : Fact (1 ≤ ENNReal.ofReal s₀) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs₀⟩
  have : Fact (1 ≤ ENNReal.ofReal s₁) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs₁⟩
  let u : ℕ → Space n → ℝ := fun m => Φ^[m] (fun _ => 0)
  have hu_mem : ∀ m, MemLp (u m) (ENNReal.ofReal s₀) volume ∧
      MemLp (u m) (ENNReal.ofReal s₁) volume := by
    intro m
    induction m with
    | zero => exact ⟨MemLp.zero, MemLp.zero⟩
    | succ m ih =>
      simp only [u, Function.iterate_succ_apply']
      exact ⟨hcon0.1 _ ih.1, hcon1.1 _ ih.2⟩
  have hdist_z : ∀ m, eLpNorm (u m - f) (ENNReal.ofReal s₀) volume ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * eLpNorm f (ENNReal.ofReal s₀) volume := by
    intro m
    induction m with
    | zero =>
      simp only [u, Function.iterate_zero_apply, pow_zero, ENNReal.ofReal_one, one_mul]
      have : (fun _ : Space n => (0 : ℝ)) - f = -f := by funext x; simp
      rw [this, eLpNorm_neg]
    | succ m ih =>
      simp only [u, Function.iterate_succ_apply']
      calc
        eLpNorm (Φ (u m) - f) (ENNReal.ofReal s₀) volume
          = eLpNorm (Φ (u m) - Φ f) (ENNReal.ofReal s₀) volume :=
            eLpNorm_congr_ae (EventuallyEq.rfl.sub hfix.symm)
        _ ≤ ENNReal.ofReal (1 / 2) * eLpNorm (u m - f) (ENNReal.ofReal s₀) volume :=
            hcon0.2 _ _ (hu_mem m).1 hf
        _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ m) *
              eLpNorm f (ENNReal.ofReal s₀) volume) := mul_le_mul_right ih _
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) * eLpNorm f (ENNReal.ofReal s₀) volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ']
  have hstep_s1 : ∀ m, eLpNorm (u (m + 1) - u m) (ENNReal.ofReal s₁) volume ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) * eLpNorm (u 1) (ENNReal.ofReal s₁) volume := by
    intro m
    induction m with
    | zero =>
      simp only [u, zero_add, Function.iterate_zero_apply, Function.iterate_one, pow_zero,
        ENNReal.ofReal_one, one_mul]
      have : Φ (fun _ : Space n => (0 : ℝ)) - (fun _ => 0) = Φ (fun _ => 0) := by funext x; simp
      rw [this]
    | succ m ih =>
      have h1 : u (m + 2) - u (m + 1) = Φ (u (m + 1)) - Φ (u m) := by
        simp [u, Function.iterate_succ_apply']
      rw [h1]
      calc
        eLpNorm (Φ (u (m + 1)) - Φ (u m)) (ENNReal.ofReal s₁) volume
          ≤ ENNReal.ofReal (1 / 2) * eLpNorm (u (m + 1) - u m) (ENNReal.ofReal s₁) volume :=
            hcon1.2 _ _ (hu_mem (m + 1)).2 (hu_mem m).2
        _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ m) *
              eLpNorm (u 1) (ENNReal.ofReal s₁) volume) := mul_le_mul_right ih _
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) * eLpNorm (u 1) (ENNReal.ofReal s₁) volume := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ']
  let ulp : ℕ → Lp ℝ (ENNReal.ofReal s₁) volume := fun m => (hu_mem m).2.toLp (u m)
  have hcauchy : CauchySeq ulp := by
    refine cauchySeq_of_le_geometric (1 / 2) ‖ulp 1‖ (by norm_num) fun m => ?_
    rw [dist_eq_norm, show ulp m - ulp (m + 1) = -(ulp (m + 1) - ulp m) by abel,
      norm_neg, Lp.norm_def]
    have heq : ⇑(ulp (m + 1) - ulp m) =ᵐ[volume] u (m + 1) - u m :=
      (Lp.coeFn_sub _ _).trans ((hu_mem (m + 1)).2.coeFn_toLp.sub (hu_mem m).2.coeFn_toLp)
    rw [eLpNorm_congr_ae heq]
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_mem 1).2.2.ne) (hstep_s1 m)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
    have hu1_norm : ‖ulp 1‖ = (eLpNorm (u 1) (ENNReal.ofReal s₁) volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hu_mem 1).2.coeFn_toLp]
    rw [hu1_norm, mul_comm]
    exact hle
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim0 : Tendsto (fun m => eLpNorm (u m - f) (ENNReal.ofReal s₀) volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hdist_z
    have hpow : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      rwa [ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.mul_const hpow (Or.inr hf.2.ne)
  have hlim1 : Tendsto (fun m => eLpNorm (u m - ⇑w) (ENNReal.ofReal s₁) volume) atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun m => ‖ulp m - w‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using hw_lim.dist (tendsto_const_nhds (x := w))
    have hof : Tendsto (fun m => ENNReal.ofReal ‖ulp m - w‖) atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hdist0
      rwa [ENNReal.ofReal_zero] at h1
    refine hof.congr fun m => ?_
    have heq : ⇑(ulp m - w) =ᵐ[volume] u m - ⇑w :=
      (Lp.coeFn_sub _ _).trans ((hu_mem m).2.coeFn_toLp.sub EventuallyEq.rfl)
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (ulp m - w)).2.ne, eLpNorm_congr_ae heq]
  have hm0 : TendstoInMeasure volume u atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hs₀0).ne'
      (fun m => (hu_mem m).1.1) hf.1 hlim0
  have hm1 : TendstoInMeasure volume u atTop (⇑w) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hs₁0).ne'
      (fun m => (hu_mem m).2.1) (Lp.memLp w).1 hlim1
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hm0.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (hm1.comp hφ_mono.tendsto_atTop).exists_seq_tendsto_ae
  have hz_eq_w : f =ᵐ[volume] ⇑w := by
    filter_upwards [hφ_ae, hψ_ae] with x hx0 hx1
    exact tendsto_nhds_unique (hx0.comp hψ_mono.tendsto_atTop) hx1
  exact (Lp.memLp w).ae_eq hz_eq_w.symm

/-- Truncation split `v^Q = aF + bF * v^{1/P}` with `aF ∈ L^q` (`∀ q ≥ r`) and arbitrarily small
`L^{(Q+1)/(Q - 1/P)}` tail norm `K * ‖bF‖ < 1/2`. -/
private lemma exists_tail_split {P Q r K : ℝ} (hP0 : 0 < P) (hQ0 : 0 < Q) (hr0 : 0 < r)
    (hPQ : 1 < P * Q) (hqr : r * Q = Q + 1)
    {v : Space n → ℝ} (hv_pos : ∀ᵐ y, 0 < v y) (hv_mem : MemLp v (ENNReal.ofReal (Q + 1)) volume) :
    ∃ aF bF : Space n → ℝ,
      Measurable aF ∧ Measurable bF ∧
      (∀ y, 0 ≤ bF y) ∧
      MemLp bF (ENNReal.ofReal ((Q + 1) / (Q - 1 / P))) volume ∧
      K * (eLpNorm bF (ENNReal.ofReal ((Q + 1) / (Q - 1 / P))) volume).toReal < 1 / 2 ∧
      (∀ q : ℝ, r ≤ q → MemLp aF (ENNReal.ofReal q) volume) ∧
      (∀ᵐ y, aF y + bF y * v y ^ (1 / P) = v y ^ Q ∧ ‖bF y * v y ^ (1 / P)‖ ≤ ‖v y‖ ^ Q) := by
  have hQ1_pos : 0 < Q + 1 := by positivity
  have hQP_pos : 0 < Q - 1 / P := sub_pos.mpr ((div_lt_iff₀ hP0).mpr (by linarith))
  let qb : ℝ := (Q + 1) / (Q - 1 / P)
  have hqb0 : 0 < qb := div_pos hQ1_pos hQP_pos
  let Vm : Space n → ℝ := hv_mem.1.mk v
  have hVm_meas : Measurable Vm := hv_mem.1.stronglyMeasurable_mk.measurable
  have hVm_ae : v =ᵐ[volume] Vm := hv_mem.1.ae_eq_mk
  have hVm_mem : MemLp Vm (ENNReal.ofReal (Q + 1)) volume := hv_mem.ae_eq hVm_ae
  have hVm_int : Integrable (fun y => ‖Vm y‖ ^ (Q + 1)) volume := by
    have h := hVm_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hQ1_pos).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hQ1_pos.le] at h
  let Sk (k : ℕ) : Set (Space n) := {y | (k : ℝ) < Vm y}
  have hSk_meas (k : ℕ) : MeasurableSet (Sk k) := measurableSet_lt measurable_const hVm_meas
  let bk (k : ℕ) (y : Space n) : ℝ := (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q - 1 / P)) y
  let ak (k : ℕ) (y : Space n) : ℝ := (Sk k)ᶜ.indicator (fun y => max (Vm y) 0 ^ Q) y
  have hbk_meas (k : ℕ) : Measurable (bk k) :=
    ((hVm_meas.max measurable_const).pow_const _).indicator (hSk_meas k)
  have hak_meas (k : ℕ) : Measurable (ak k) :=
    ((hVm_meas.max measurable_const).pow_const _).indicator (hSk_meas k).compl
  have hbk_mem (k : ℕ) : MemLp (bk k) (ENNReal.ofReal qb) volume ∧
      eLpNorm (bk k) (ENNReal.ofReal qb) volume =
        ENNReal.ofReal ((∫ y, (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y) ^ (1 / qb)) := by
    have hpow : ∀ y, ‖bk k y‖ ^ qb = (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y := by
      intro y
      by_cases hy : y ∈ Sk k
      · dsimp only [bk]
        rw [indicator_of_mem hy, indicator_of_mem hy,
          Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) _),
          ← rpow_mul (le_max_right _ _)]
        congr 1; dsimp only [qb]; exact mul_div_cancel₀ (Q + 1) hQP_pos.ne'
      · dsimp only [bk]
        rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero, zero_rpow hqb0.ne']
    have hint_k : Integrable (fun y => ‖bk k y‖ ^ qb) volume := by
      refine hVm_int.mono' ((hbk_meas k).norm.pow_const qb).aestronglyMeasurable (.of_forall fun y => ?_)
      rw [hpow y]
      by_cases hy : y ∈ Sk k
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
        exact rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hQ1_pos.le
      · rw [indicator_of_notMem hy, norm_zero]; exact rpow_nonneg (norm_nonneg _) _
    have hmem : MemLp (bk k) (ENNReal.ofReal qb) volume := by
      refine (integrable_norm_rpow_iff (hbk_meas k).aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hqb0).ne' ENNReal.ofReal_ne_top).mp ?_
      rwa [ENNReal.toReal_ofReal hqb0.le]
    refine ⟨hmem, ?_⟩
    have hnn_int : 0 ≤ ∫ y, (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y :=
      integral_nonneg fun y => by
        by_cases hy : y ∈ Sk k
        · rw [indicator_of_mem hy]; exact rpow_nonneg (le_max_right _ _) _
        · simp [indicator_of_notMem hy]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hqb0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hqb0.le,
      ← ENNReal.ofReal_rpow_of_nonneg hnn_int (one_div_pos.mpr hqb0).le]
    congr 1
    have heq_f : (fun y => ‖bk k y‖ₑ ^ qb) = fun y => ENNReal.ofReal (‖bk k y‖ ^ qb) := by
      funext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqb0.le]
    rw [heq_f, ← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun y => rpow_nonneg (norm_nonneg _) _)]
    exact congrArg ENNReal.ofReal (integral_congr_ae (.of_forall hpow))
  have htail_lim : Tendsto (fun k : ℕ =>
      ∫ y, (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun y => ‖Vm y‖ ^ (Q + 1))
      (F := fun (k : ℕ) => (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)))
      (f := fun _ => (0 : ℝ))
      (fun k => (((hVm_meas.max measurable_const).pow_const _).indicator (hSk_meas k)).aestronglyMeasurable)
      hVm_int
      (fun k => .of_forall fun y => by
        by_cases hy : y ∈ Sk k
        · rw [indicator_of_mem hy, Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
          exact rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hQ1_pos.le
        · rw [indicator_of_notMem hy, norm_zero]; exact rpow_nonneg (norm_nonneg _) _)
      (.of_forall fun y => tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_gt (Vm y)
        filter_upwards [eventually_ge_atTop N] with k hk
        have hnot : y ∉ Sk k := by
          change ¬ ((k : ℝ) < Vm y)
          have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        exact (indicator_of_notMem hnot _).symm))
    simpa only [integral_zero] using hlim
  have hnorm_lim : Tendsto (fun k : ℕ => (eLpNorm (bk k) (ENNReal.ofReal qb) volume).toReal) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ (1 / qb)) 0 :=
      continuousAt_id.rpow_const (Or.inr (one_div_pos.mpr hqb0).le)
    have h0 : (0 : ℝ) ^ (1 / qb) = 0 := zero_rpow (one_div_pos.mpr hqb0).ne'
    have hlim : Tendsto (fun k : ℕ =>
        (∫ y, (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y) ^ (1 / qb)) atTop (𝓝 0) := by
      have h1 := hcont.tendsto.comp htail_lim
      rw [h0] at h1
      exact h1
    refine hlim.congr fun k => ?_
    have hnn_int : 0 ≤ ∫ y, (Sk k).indicator (fun y => max (Vm y) 0 ^ (Q + 1)) y :=
      integral_nonneg fun y => by
        by_cases hy : y ∈ Sk k
        · rw [indicator_of_mem hy]; exact rpow_nonneg (le_max_right _ _) _
        · simp [indicator_of_notMem hy]
    rw [(hbk_mem k).2, ENNReal.toReal_ofReal (rpow_nonneg hnn_int _)]
  have hnorm_limK : Tendsto (fun k : ℕ => K * (eLpNorm (bk k) (ENNReal.ofReal qb) volume).toReal) atTop (𝓝 0) := by
    simpa using hnorm_lim.const_mul K
  obtain ⟨k, hk_small⟩ := (hnorm_limK.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have haF_mem_r : MemLp (ak k) (ENNReal.ofReal r) volume := by
    have hvQ := (memLp_norm_rpow_exact hr0 hQ0 (hqr ▸ hVm_mem)).1
    refine hvQ.mono' (hak_meas k).aestronglyMeasurable (.of_forall fun y => ?_)
    by_cases hy : y ∈ Sk k
    · dsimp only [ak]; rw [indicator_of_notMem (notMem_compl_iff.mpr hy), norm_zero]
      exact rpow_nonneg (norm_nonneg _) _
    · dsimp only [ak]; rw [indicator_of_mem (mem_compl hy),
        Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
      exact rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hQ0.le
  refine ⟨ak k, bk k, hak_meas k, hbk_meas k, fun y => ?_, (hbk_mem k).1, hk_small, fun q hq => ?_, ?_⟩
  · by_cases hy : y ∈ Sk k
    · dsimp only [bk]; rw [indicator_of_mem hy]; exact rpow_nonneg (le_max_right _ _) _
    · dsimp only [bk]; simp [indicator_of_notMem hy]
  · refine memLp_of_memLp_of_bound hr0 hq (rpow_nonneg (Nat.cast_nonneg k) Q) haF_mem_r fun y => ?_
    by_cases hy : y ∈ Sk k
    · dsimp only [ak]; rw [indicator_of_notMem (notMem_compl_iff.mpr hy), norm_zero]
      exact rpow_nonneg (Nat.cast_nonneg k) Q
    · dsimp only [ak]; rw [indicator_of_mem (mem_compl hy),
        Real.norm_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
      exact rpow_le_rpow (le_max_right _ _) (max_le (not_lt.mp hy) (Nat.cast_nonneg k)) hQ0.le
  · filter_upwards [hv_pos, hVm_ae] with y hy hvm
    have hpos_v : 0 < Vm y := hvm ▸ hy
    rw [hvm]
    by_cases hmem : y ∈ Sk k
    · dsimp only [ak, bk]
      rw [indicator_of_notMem (notMem_compl_iff.mpr hmem), zero_add,
        indicator_of_mem hmem, max_eq_left hpos_v.le, ← rpow_add hpos_v,
        show Q - 1 / P + 1 / P = Q by ring,
        Real.norm_of_nonneg (rpow_nonneg hpos_v.le _), Real.norm_of_nonneg hpos_v.le]
      exact ⟨rfl, le_rfl⟩
    · dsimp only [ak, bk]
      rw [indicator_of_notMem hmem, zero_mul, add_zero, norm_zero,
        indicator_of_mem (mem_compl hmem), max_eq_left hpos_v.le]
      exact ⟨rfl, rpow_nonneg (norm_nonneg _) _⟩

/-- Sublinear-capable Banach contraction regularity lift for unweighted critical HLS (`1 < E.P`):
produces `δ > 0` with `MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - δ)⁻¹) volume`. -/
private lemma unweighted_contraction_lift [NeZero n] (E : Exponents n)
    (hβ : E.β = 0) (hγ : E.γ = 0) (hPgt : 1 < E.P)
    {z : Pair n} (hz : E.solves z) :
    ∃ δ > 0, δ < 1 / (E.P + 1) ∧
      MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - δ)⁻¹) volume := by
  have ha := E.admissible
  have hid := Riesz.steinWeiss ha
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hPQ : 1 < E.P * E.Q := E.product
  have hQP_pos : 0 < E.Q - 1 / E.P := sub_pos.mpr ((div_lt_iff₀ hP0).mpr (by linarith))
  have hP1_pos : 0 < E.P + 1 := by positivity
  have hQ1_pos : 0 < E.Q + 1 := by positivity
  have hpr : E.p * E.P = E.P + 1 := by
    have : 0 < E.p - 1 := sub_pos.mpr hp1
    unfold Exponents.P; field_simp; ring
  have hqr : E.r * E.Q = E.Q + 1 := by
    have : 0 < E.r - 1 := sub_pos.mpr hr1
    unfold Exponents.Q; field_simp; ring
  have h1p : 1 / E.p - E.α / n = 1 / (E.Q + 1) := by
    have hhyp := ha.hyperbola
    rw [hβ, hγ, zero_add, zero_add] at hhyp
    have h1r' : 1 / E.r = E.Q / (E.Q + 1) := by
      have : E.r = (E.Q + 1) / E.Q := eq_div_of_mul_eq hQ0.ne' hqr
      rw [this]; field_simp [hQ0.ne', hQ1_pos.ne']
    have hfrac : ((n : ℝ) - E.α) / n = 1 - E.α / n := by field_simp [hn.ne']
    rw [h1r', hfrac] at hhyp
    have : 1 - E.Q / (E.Q + 1) = 1 / (E.Q + 1) := by field_simp [hQ1_pos.ne']; ring
    linarith
  have h1r : 1 / E.r - E.α / n = 1 / (E.P + 1) := by
    have hhyp := ha.hyperbola
    rw [hβ, hγ, zero_add, zero_add] at hhyp
    have h1p' : 1 / E.p = E.P / (E.P + 1) := by
      have : E.p = (E.P + 1) / E.P := eq_div_of_mul_eq hP0.ne' hpr
      rw [this]; field_simp [hP0.ne', hP1_pos.ne']
    have hfrac : ((n : ℝ) - E.α) / n = 1 - E.α / n := by field_simp [hn.ne']
    rw [h1p', hfrac] at hhyp
    have : 1 - E.P / (E.P + 1) = 1 / (E.P + 1) := by field_simp [hP1_pos.ne']; ring
    linarith
  let θ : ℝ := min (1 / (2 * (E.P + 1))) (1 / (2 * E.P * (E.Q + 1)))
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_u : θ < 1 / (E.P + 1) :=
    (min_le_left _ _).trans_lt (by rw [div_lt_div_iff₀ (by positivity) hP1_pos]; nlinarith)
  have hθ_v : E.P * θ < 1 / (E.Q + 1) := by
    have hle : θ ≤ 1 / (2 * E.P * (E.Q + 1)) := min_le_right _ _
    calc
      E.P * θ ≤ E.P * (1 / (2 * E.P * (E.Q + 1))) := mul_le_mul_of_nonneg_left hle hP0.le
      _ = 1 / (2 * (E.Q + 1)) := by field_simp [hP0.ne', hQ1_pos.ne']
      _ < 1 / (E.Q + 1) := by rw [div_lt_div_iff₀ (by positivity) hQ1_pos]; nlinarith
  let l : ℝ := (n : ℝ) - E.α
  have hls_pair : ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ θ →
      let s := (1 / (E.P + 1) - ϑ)⁻¹
      let q₁ := s / E.P
      let t₁ := (1 / (E.Q + 1) - E.P * ϑ)⁻¹
      let q₂ := (1 / E.r - ϑ)⁻¹
      0 < s ∧ 1 < q₁ ∧ 0 < t₁ ∧ 1 < q₂ ∧
      (1 / t₁ = 1 / q₁ - E.α / n) ∧ (1 / s = 1 / q₂ - E.α / n) ∧
      (∃ C₁ < ⊤, ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₁) volume →
        (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
        MemLp (pot l g) (ENNReal.ofReal t₁) volume ∧
        eLpNorm (pot l g) (ENNReal.ofReal t₁) volume ≤ C₁ * eLpNorm g (ENNReal.ofReal q₁) volume) ∧
      (∃ C₂ < ⊤, ∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₂) volume →
        (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
        MemLp (pot l g) (ENNReal.ofReal s) volume ∧
        eLpNorm (pot l g) (ENNReal.ofReal s) volume ≤ C₂ * eLpNorm g (ENNReal.ofReal q₂) volume) := by
    intro ϑ hϑ0 hϑle s q₁ t₁ q₂
    have hs_inv : 0 < 1 / (E.P + 1) - ϑ := by linarith
    have hs0 : 0 < s := inv_pos.mpr hs_inv
    have ht_inv : 0 < 1 / (E.Q + 1) - E.P * ϑ := by nlinarith
    have ht0 : 0 < t₁ := inv_pos.mpr ht_inv
    have hq₁_inv : 1 / q₁ = 1 / E.p - E.P * ϑ := by
      dsimp only [q₁, s]
      rw [one_div, inv_div, div_inv_eq_mul, mul_sub]
      have : E.P * (1 / (E.P + 1)) = 1 / E.p := by
        have : E.p = (E.P + 1) / E.P := eq_div_of_mul_eq hP0.ne' hpr
        rw [this]; field_simp [hP0.ne', hP1_pos.ne']
      rw [this]
    have hq₁0 : 0 < q₁ := div_pos hs0 hP0
    have hq₁1 : 1 < q₁ := by
      rw [← div_lt_one hq₁0, hq₁_inv]
      have : 1 / E.p < 1 := (div_lt_one hp0).mpr hp1
      nlinarith
    have hq₂_inv0 : 0 < 1 / E.r - ϑ := by
      have : 1 / (E.P + 1) < 1 / E.r := by linarith [div_pos ha.order hn]
      linarith
    have hq₂0 : 0 < q₂ := inv_pos.mpr hq₂_inv0
    have hq₂1 : 1 < q₂ := by
      rw [← div_lt_one hq₂0, one_div, inv_inv]
      have : 1 / E.r < 1 := (div_lt_one hr0).mpr hr1
      linarith
    have hrel1 : 1 / t₁ = 1 / q₁ - E.α / n := by
      dsimp only [t₁]; rw [one_div, inv_inv, hq₁_inv]; linarith
    have hrel2 : 1 / s = 1 / q₂ - E.α / n := by
      dsimp only [s, q₂]; simp only [one_div, inv_inv]
      linarith [show E.r⁻¹ - E.α / ↑n = (E.P + 1)⁻¹ by simpa [one_div] using h1r]
    exact ⟨hs0, hq₁1, ht0, hq₂1, hrel1, hrel2,
      hls_real ha.order ha.subdim hq₁1 ht0 hrel1,
      hls_real ha.order ha.subdim hq₂1 hs0 hrel2⟩
  obtain ⟨hs0_0, hq1_0, ht0_0, hq2_0, _, _, ⟨C1_0, hC1_0, hbd1_0⟩, ⟨C2_0, hC2_0, hbd2_0⟩⟩ :=
    hls_pair 0 le_rfl hθ0.le
  obtain ⟨hs0_1, hq1_1, ht0_1, hq2_1, _, _, ⟨C1_1, hC1_1, hbd1_1⟩, ⟨C2_1, hC2_1, hbd2_1⟩⟩ :=
    hls_pair θ hθ0.le le_rfl
  let qb : ℝ := (E.Q + 1) / (E.Q - 1 / E.P)
  have hqb0 : 0 < qb := div_pos hQ1_pos hQP_pos
  let K : ℝ := max (C2_0.toReal * C1_0.toReal ^ (1 / E.P)) (C2_1.toReal * C1_1.toReal ^ (1 / E.P)) + 1
  obtain ⟨aF, bF, _haF_meas, hbF_meas, hbF_nn, hbF_mem, hk_small, haF_mem_q, hsplit_ae⟩ :=
    exists_tail_split (K := K) hP0 hQ0 hr0 hPQ hqr (hz.1.mono fun _ h => h.2) hz.2.2.1
  -- Unified contraction property for any `ϑ ∈ [0, θ]`
  have hcontract : ∀ (ϑ : ℝ) (hϑ0 : 0 ≤ ϑ) (hϑle : ϑ ≤ θ),
      let s := (1 / (E.P + 1) - ϑ)⁻¹
      let q₁ := s / E.P
      let t₁ := (1 / (E.Q + 1) - E.P * ϑ)⁻¹
      let q₂ := (1 / E.r - ϑ)⁻¹
      ∀ (C₁ C₂ : ℝ≥0∞), C₁ < ⊤ → C₂ < ⊤ →
        C₂.toReal * C₁.toReal ^ (1 / E.P) ≤ K →
        (∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₁) volume →
          (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
          MemLp (pot l g) (ENNReal.ofReal t₁) volume ∧
          eLpNorm (pot l g) (ENNReal.ofReal t₁) volume ≤ C₁ * eLpNorm g (ENNReal.ofReal q₁) volume) →
        (∀ {g : Space n → ℝ}, MemLp g (ENNReal.ofReal q₂) volume →
          (∀ᵐ x, Integrable (fun y => riesz l x y * g y)) ∧
          MemLp (pot l g) (ENNReal.ofReal s) volume ∧
          eLpNorm (pot l g) (ENNReal.ofReal s) volume ≤ C₂ * eLpNorm g (ENNReal.ofReal q₂) volume) →
        (∀ u : Space n → ℝ, MemLp u (ENNReal.ofReal s) volume →
          MemLp (phiOp l E.P aF bF u) (ENNReal.ofReal s) volume) ∧
        (∀ u₁ u₂ : Space n → ℝ, MemLp u₁ (ENNReal.ofReal s) volume →
          MemLp u₂ (ENNReal.ofReal s) volume →
          eLpNorm (phiOp l E.P aF bF u₁ - phiOp l E.P aF bF u₂) (ENNReal.ofReal s) volume ≤
            ENNReal.ofReal (1 / 2) * eLpNorm (u₁ - u₂) (ENNReal.ofReal s) volume) := by
    intro ϑ hϑ0 hϑle s q₁ t₁ q₂ C₁ C₂ hC₁ hC₂ hCK h1 h2
    have hs_inv : 0 < 1 / (E.P + 1) - ϑ := by linarith
    have hs0 : 0 < s := inv_pos.mpr hs_inv
    have ht_inv : 0 < 1 / (E.Q + 1) - E.P * ϑ := by nlinarith
    have ht0 : 0 < t₁ := inv_pos.mpr ht_inv
    have hq₂_inv : 0 < 1 / E.r - ϑ := by
      have : 1 / (E.P + 1) < 1 / E.r := by linarith [div_pos ha.order hn]
      linarith
    have hq₂0 : 0 < q₂ := inv_pos.mpr hq₂_inv
    have hrq₂ : E.r ≤ q₂ := by
      dsimp only [q₂]
      conv_lhs => rw [← inv_inv E.r]
      exact (inv_le_inv₀ (inv_pos.mpr hr0) hq₂_inv).mpr (by rw [one_div]; linarith)
    have hholder : ENNReal.HolderTriple (ENNReal.ofReal qb) (ENNReal.ofReal (t₁ * E.P))
        (ENNReal.ofReal q₂) := by
      constructor
      rw [← ENNReal.ofReal_inv_of_pos hqb0, ← ENNReal.ofReal_inv_of_pos (mul_pos ht0 hP0),
        ← ENNReal.ofReal_inv_of_pos hq₂0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [qb, t₁, q₂]
      rw [inv_inv, mul_inv, inv_inv]
      have h1r' : 1 / E.r = E.Q / (E.Q + 1) := by
        have : E.r = (E.Q + 1) / E.Q := eq_div_of_mul_eq hQ0.ne' hqr
        rw [this]; field_simp [hQ0.ne', hQ1_pos.ne']
      rw [h1r']
      field_simp [hP0.ne', hQ1_pos.ne']
      ring
    have hle_const : C₂ * (eLpNorm bF (ENNReal.ofReal qb) volume * C₁ ^ (1 / E.P)) ≤
        ENNReal.ofReal (1 / 2) := by
      have hC1_rpow_ne : C₁ ^ (1 / E.P) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hP0).le hC₁.ne
      have hne : C₂ * (eLpNorm bF (ENNReal.ofReal qb) volume * C₁ ^ (1 / E.P)) ≠ ⊤ :=
        ENNReal.mul_ne_top hC₂.ne (ENNReal.mul_ne_top hbF_mem.2.ne hC1_rpow_ne)
      rw [← ENNReal.ofReal_toReal hne]
      apply ENNReal.ofReal_le_ofReal
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
      calc
        C₂.toReal * ((eLpNorm bF (ENNReal.ofReal qb) volume).toReal * C₁.toReal ^ (1 / E.P))
          = (C₂.toReal * C₁.toReal ^ (1 / E.P)) * (eLpNorm bF (ENNReal.ofReal qb) volume).toReal := by ring
        _ ≤ K * (eLpNorm bF (ENNReal.ofReal qb) volume).toReal :=
            mul_le_mul_of_nonneg_right hCK ENNReal.toReal_nonneg
        _ ≤ 1 / 2 := hk_small.le
    exact contraction_step hPgt.le hs0 ht0 (div_mul_cancel₀ s hP0.ne')
      (haF_mem_q q₂ hrq₂) hbF_mem hbF_nn hle_const h1 h2
  -- Instantiate contraction at `ϑ = 0` (`s = E.P + 1`) and `ϑ = θ` (`s₁ = (1/(E.P+1) - θ)⁻¹`)
  have hcon0 := hcontract 0 le_rfl hθ0.le C1_0 C2_0 hC1_0 hC2_0
    (by
      dsimp only [K]
      linarith [le_max_left (C2_0.toReal * C1_0.toReal ^ (1 / E.P))
        (C2_1.toReal * C1_1.toReal ^ (1 / E.P))]) hbd1_0 hbd2_0
  have hcon1 := hcontract θ hθ0.le le_rfl C1_1 C2_1 hC1_1 hC2_1
    (by
      dsimp only [K]
      linarith [le_max_right (C2_0.toReal * C1_0.toReal ^ (1 / E.P))
        (C2_1.toReal * C1_1.toReal ^ (1 / E.P))]) hbd1_1 hbd2_1
  have hs0_eq : (1 / (E.P + 1) - (0 : ℝ))⁻¹ = E.P + 1 := by simp
  rw [hs0_eq] at hcon0
  let s₁ : ℝ := (1 / (E.P + 1) - θ)⁻¹
  have hs₁_ge1 : 1 ≤ s₁ := by
    have : 1 / (E.P + 1) - θ < 1 := by
      have : 1 / (E.P + 1) < 1 := (div_lt_one hP1_pos).mpr (by linarith)
      linarith
    exact (one_le_inv₀ (by linarith)).mpr this.le
  -- `z.1` is a fixed point of `phiOp l E.P aF bF` a.e.
  have hfix : phiOp l E.P aF bF z.1 =ᵐ[volume] z.1 := by
    have hpot_z1 : pot l (fun w => ‖z.1 w‖ ^ E.P) =ᵐ[volume] z.2 := by
      filter_upwards [hz.2.2.2.2] with y hy
      rw [hy]
      unfold Exponents.potential pot
      rw [hγ, hβ, neg_zero, rpow_zero, one_mul]
      refine integral_congr_ae ?_
      filter_upwards [hz.1] with w hw
      simp [l, Real.norm_of_nonneg hw.1.le]
    have hsum_ae : (fun y => aF y + bF y * pot l (fun w => ‖z.1 w‖ ^ E.P) y ^ (1 / E.P)) =ᵐ[volume]
        fun y => z.2 y ^ E.Q := by
      filter_upwards [hsplit_ae, hpot_z1] with y hsp hpz
      rw [hpz]; exact hsp.1
    have hqP0 : (E.P + 1) / E.P * E.P = E.P + 1 := div_mul_cancel₀ _ hP0.ne'
    have hz1_p := (memLp_norm_rpow_exact (div_pos hP1_pos hP0) hP0 (hqP0.symm ▸ hz.2.1)).1
    have hqP_eq : (E.P + 1) / E.P = (1 / (E.P + 1) - 0)⁻¹ / E.P := by simp
    have hpot_z1_mem := (hbd1_0 (hqP_eq ▸ hz1_p)).2.1
    have hq2_eq0 : (1 / E.r - 0)⁻¹ = E.r := by simp
    have hbd2_r := hbd2_0 (g := fun y => bF y * pot l (fun w => ‖z.1 w‖ ^ E.P) y ^ (1 / E.P))
    have haF_int := (hbd2_0 (hq2_eq0.symm ▸ haF_mem_q E.r le_rfl)).1
    have hbg_mem : MemLp (fun y => bF y * pot l (fun w => ‖z.1 w‖ ^ E.P) y ^ (1 / E.P))
        (ENNReal.ofReal (1 / E.r - 0)⁻¹) volume := by
      rw [hq2_eq0]
      have hz2Q := (memLp_norm_rpow_exact hr0 hQ0 (hqr ▸ hz.2.2.1)).1
      refine hz2Q.mono' (hbF_meas.aestronglyMeasurable.mul
        ((hpot_z1_mem.1.aemeasurable.pow_const (1 / E.P)).aestronglyMeasurable)) ?_
      filter_upwards [hsplit_ae, hpot_z1] with y hsp hpz
      rw [hpz]; exact hsp.2
    have hbg_int := (hbd2_r hbg_mem).1
    filter_upwards [hz.2.2.2.1, haF_int, hbg_int] with x hxz ha_x hb_x
    rw [hxz]
    unfold phiOp Exponents.potential
    rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
    change (∫ y, riesz l x y * aF y) +
        (∫ y, riesz l x y * (bF y * pot l (fun w => ‖z.1 w‖ ^ E.P) y ^ (1 / E.P))) = _
    rw [← integral_add ha_x hb_x]
    refine integral_congr_ae ?_
    filter_upwards [hsum_ae] with y hy
    dsimp only [l] at hy ⊢
    rw [rpow_zero, mul_one, ← mul_add]
    exact congrArg (riesz ((n : ℝ) - E.α) x y * ·) hy
  exact ⟨θ, hθ0, hθ_u, picard_lift_memLp (by linarith) hs₁_ge1 (phiOp l E.P aF bF) hz.2.1 hfix hcon0 hcon1⟩

/-- Near-ball integrability of `|y|^{-l}` in `L^q` when `l * q < n`. -/
private lemma ball_kernel_memLp [NeZero n] {l q : ℝ} (hq : 0 < q) (hl : l * q < n) :
    MemLp ((ball (0 : Space n) 1).indicator (fun y => ‖y‖ ^ (-l))) (ENNReal.ofReal q) volume := by
  rw [memLp_indicator_iff_restrict measurableSet_ball]
  have hm : Measurable (fun y : Space n => ‖y‖ ^ (-l)) := by fun_prop
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  have h := PDEResLib.setLIntegral_ball_enorm_sub_rpow (μ := (volume : Measure (Space n)))
    (sub_pos.mpr hl) one_pos (0 : Space n)
  rw [hn, sub_right_comm, sub_self, zero_sub] at h
  refine ⟨(hm.norm.pow_const q).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : (∫⁻ y in ball (0 : Space n) 1, ‖‖‖y‖ ^ (-l)‖ ^ q‖ₑ) =
      ∫⁻ y in ball (0 : Space n) 1, ‖(0 : Space n) - y‖ₑ ^ (-(l * q)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : Space n))] with y hy
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [zero_sub, enorm_neg, Real.norm_of_nonneg (rpow_nonneg hpos.le _),
      ← rpow_mul hpos.le, neg_mul,
      Real.enorm_eq_ofReal (rpow_nonneg hpos.le _),
      ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
  rw [he, h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- Far-complement integrability of `|y|^{-l}` in `L^q` when `n < l * q`. -/
private lemma compl_ball_kernel_memLp [NeZero n] {l q : ℝ} (hq : 0 < q) (hl : (n : ℝ) < l * q) :
    MemLp ((ball (0 : Space n) 1)ᶜ.indicator (fun y => ‖y‖ ^ (-l))) (ENNReal.ofReal q) volume := by
  rw [memLp_indicator_iff_restrict measurableSet_ball.compl]
  have hm : Measurable (fun y : Space n => ‖y‖ ^ (-l)) := by fun_prop
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  let F : ℝ → ℝ := fun r => (Ici (1 : ℝ)).indicator (fun r => r ^ (-(l * q))) r
  have hF_int : Integrable (fun y : Space n => F ‖y‖) volume := by
    have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
    rw [integrable_fun_norm_addHaar volume (f := F), hn]
    have heq : EqOn (fun r : ℝ => r ^ (n - 1) • F r)
        (fun r => (Ici (1 : ℝ)).indicator (fun r => r ^ ((n : ℝ) - 1 - l * q)) r) (Ioi 0) := by
      intro r hr
      by_cases h1 : 1 ≤ r
      · simp only [F, indicator_of_mem (mem_Ici.mpr h1), smul_eq_mul]
        have hr0 : 0 < r := zero_lt_one.trans_le h1
        rw [← rpow_natCast r (n - 1), ← rpow_add hr0, Nat.cast_sub NeZero.one_le, Nat.cast_one,
          ← sub_eq_add_neg]
      · have h1' : r ∉ Ici (1 : ℝ) := h1
        simp [F, indicator_of_notMem h1']
    rw [integrableOn_congr_fun heq measurableSet_Ioi]
    have hIoi : IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - 1 - l * q)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hIci : IntegrableOn (fun r : ℝ => r ^ ((n : ℝ) - 1 - l * q)) (Ici 1) volume :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    have hfull : Integrable ((Ici (1 : ℝ)).indicator (fun r : ℝ => r ^ ((n : ℝ) - 1 - l * q))) volume :=
      hIci.integrable_indicator measurableSet_Ici
    exact hfull.integrableOn
  refine hF_int.integrableOn.congr_fun (fun y hy => ?_) measurableSet_ball.compl
  have hy1 : 1 ≤ ‖y‖ := by
    simpa [mem_compl_iff, mem_ball, dist_zero_right] using hy
  simp only [F, indicator_of_mem (mem_Ici.mpr hy1),
    Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _), ← rpow_mul (norm_nonneg _), neg_mul]

/-- Convolution of `f ∈ L^p` (`1 ≤ p < ∞`) with `g ∈ L^q` (`1/p + 1/q = 1`) is continuous and
globally bounded on `Space n`. -/
private lemma conv_cont_bdd {f g : Space n → ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 1] (hp : p ≠ ∞)
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    Continuous (fun x => ∫ y, f (x - y) * g y) ∧
    (∀ x, Integrable (fun y => f (x - y) * g y)) ∧
    ∃ B ≥ 0, ∀ x, ‖∫ y, f (x - y) * g y‖ ≤ B := by
  let S (x : Space n) : C(Space n, Space n) := ⟨fun y => x - y, by fun_prop⟩
  have hs : Continuous S := ContinuousMap.continuous_of_continuous_uncurry _
    (by change Continuous (fun z : Space n × Space n => z.1 - z.2); fun_prop)
  have hm (x : Space n) : MeasurePreserving (S x) volume volume :=
    Measure.measurePreserving_sub_left _ _
  let a := hf.toLp f
  let b := hg.toLp g
  let A (x : Space n) := Lp.compMeasurePreserving (S x) (hm x) a
  have hc : Continuous A := (continuous_const (y := a)).compMeasurePreservingLp hs hm hp
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing (volume : Measure (Space n)) p q
  have ht : Continuous (fun x => L (A x) b) := (L.continuous.comp hc).clm_apply continuous_const
  have hcont : Continuous (fun x => ∫ y, f (x - y) * g y) := by
    refine ht.congr fun x => ?_
    have ha : ⇑(A x) =ᵐ[volume] fun y => f (x - y) :=
      (Lp.coeFn_compMeasurePreserving a (hm x)).trans
        ((hm x).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
    unfold L
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [ha, hg.coeFn_toLp] with y hy hy'
    dsimp only [b]; rw [hy, hy']; rfl
  have hint : ∀ x, Integrable (fun y => f (x - y) * g y) := fun x =>
    (hf.comp_measurePreserving (hm x)).integrable_mul hg
  refine ⟨hcont, hint, (eLpNorm f p volume * eLpNorm g q volume).toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  have h1 : ‖∫ y, f (x - y) * g y‖ ≤ (eLpNorm (fun y => f (x - y) * g y) 1 volume).toReal := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun y => norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_enorm (hint x), ← eLpNorm_one_eq_lintegral_enorm]
  refine h1.trans (ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne) ?_)
  have hsmul : eLpNorm (fun y => f (x - y) * g y) 1 volume ≤
      eLpNorm (fun y => f (x - y)) p volume * eLpNorm g q volume := by
    have hle : eLpNorm ((f ∘ S x) • g) 1 volume ≤
        eLpNorm (f ∘ S x) p volume * eLpNorm g q volume :=
      eLpNorm_smul_le_mul_eLpNorm hg.1 (hf.comp_measurePreserving (hm x)).1
    exact hle
  have hshift : eLpNorm (fun y => f (x - y)) p volume = eLpNorm f p volume :=
    eLpNorm_comp_measurePreserving hf.1 (hm x)
  rwa [hshift] at hsmul

/-- If `g ∈ L^{q₁} ∩ L^{q₂}` with `1 < q₁ < n / α < q₂` (or `q₂ = ∞`), then `pot (n - α) g` is
everywhere integrable, continuous, and globally bounded on `Space n`. -/
private lemma pot_cont_bdd_of_straddle [NeZero n] {α q₁ q₂ : ℝ}
    (hα0 : 0 < α) (hαn : α < n) (hq₁1 : 1 < q₁) (hq₁ : q₁ < n / α) (hq₂ : n / α < q₂)
    {g : Space n → ℝ} (hg₁ : MemLp g (ENNReal.ofReal q₁) volume)
    (hg₂ : MemLp g (ENNReal.ofReal q₂) volume) :
    Continuous (pot ((n : ℝ) - α) g) ∧
    (∀ x, Integrable (fun y => riesz ((n : ℝ) - α) x y * g y)) ∧
    MemLp (pot ((n : ℝ) - α) g) ∞ volume := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let l : ℝ := (n : ℝ) - α
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁1
  have hq₂1 : 1 < q₂ := (one_lt_div hα0 |>.mpr hαn).trans hq₂
  have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂1
  let p₁ := q₁ / (q₁ - 1)
  let p₂ := q₂ / (q₂ - 1)
  have hp₁1 : 1 < p₁ := by dsimp only [p₁]; rw [one_lt_div (sub_pos.mpr hq₁1)]; linarith
  have hp₂1 : 1 < p₂ := by dsimp only [p₂]; rw [one_lt_div (sub_pos.mpr hq₂1)]; linarith
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁1
  have hp₂0 : 0 < p₂ := zero_lt_one.trans hp₂1
  have hlp₂ : l * p₂ < n := by
    have h1 : 1 / q₂ < α / n := by rw [div_lt_div_iff₀ hq₂0 hn]; linarith [(div_lt_iff₀ hα0).mp hq₂]
    have h2 : l / n < 1 / p₂ := by
      have hp2i : 1 / p₂ = 1 - 1 / q₂ := by dsimp only [p₂]; field_simp [hq₂0.ne', (sub_pos.mpr hq₂1).ne']
      rw [hp2i]; dsimp only [l]; rw [sub_div, div_self hn.ne']; linarith
    have := (div_lt_div_iff₀ hn hp₂0).mp h2; linarith
  have hlp₁ : (n : ℝ) < l * p₁ := by
    have h1 : α / n < 1 / q₁ := by rw [div_lt_div_iff₀ hn hq₁0]; linarith [(lt_div_iff₀ hα0).mp hq₁]
    have h2 : 1 / p₁ < l / n := by
      have hp1i : 1 / p₁ = 1 - 1 / q₁ := by dsimp only [p₁]; field_simp [hq₁0.ne', (sub_pos.mpr hq₁1).ne']
      rw [hp1i]; dsimp only [l]; rw [sub_div, div_self hn.ne']; linarith
    have := (div_lt_div_iff₀ hp₁0 hn).mp h2; linarith
  have : Fact (1 ≤ ENNReal.ofReal p₁) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₁1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q₁) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq₁1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal p₂) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₂1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q₂) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq₂1.le⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal p₁) (ENNReal.ofReal q₁) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hp₁0, ← ENNReal.ofReal_inv_of_pos hq₁0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]
    have : p₁⁻¹ + q₁⁻¹ = 1 := by dsimp only [p₁]; field_simp [hq₁0.ne', (sub_pos.mpr hq₁1).ne']; ring
    rw [this, ENNReal.ofReal_one]
  have : ENNReal.HolderTriple (ENNReal.ofReal p₂) (ENNReal.ofReal q₂) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hp₂0, ← ENNReal.ofReal_inv_of_pos hq₂0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]
    have : p₂⁻¹ + q₂⁻¹ = 1 := by dsimp only [p₂]; field_simp [hq₂0.ne', (sub_pos.mpr hq₂1).ne']; ring
    rw [this, ENNReal.ofReal_one]
  obtain ⟨hc1, hi1, B1, hB1, hb1⟩ :=
    conv_cont_bdd ENNReal.ofReal_ne_top (compl_ball_kernel_memLp hp₁0 hlp₁) hg₁
  obtain ⟨hc2, hi2, B2, hB2, hb2⟩ :=
    conv_cont_bdd ENNReal.ofReal_ne_top (ball_kernel_memLp hp₂0 hlp₂) hg₂
  have hsplit : ∀ x y, riesz l x y * g y =
      (ball (0 : Space n) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y +
      (ball (0 : Space n) 1).indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y := by
    intro x y
    by_cases h : x - y ∈ ball (0 : Space n) 1
    · simp [riesz, indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.mpr h)]
    · simp [riesz, indicator_of_notMem h, indicator_of_mem (mem_compl h)]
  have hint : ∀ x, Integrable (fun y => riesz l x y * g y) := fun x =>
    ((hi1 x).add (hi2 x)).congr (.of_forall fun y => (hsplit x y).symm)
  have hpot_eq : pot l g = fun x =>
      (∫ y, (ball (0 : Space n) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y) +
      (∫ y, (ball (0 : Space n) 1).indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y) := by
    funext x
    unfold pot
    rw [← integral_add (hi1 x) (hi2 x)]
    exact integral_congr_ae (.of_forall (hsplit x))
  rw [hpot_eq]
  refine ⟨hc1.add hc2, hint, memLp_top_of_bound (hc1.add hc2).aestronglyMeasurable (B1 + B2)
    (.of_forall fun x => (norm_add_le _ _).trans (add_le_add (hb1 x) (hb2 x)))⟩

/-- Companion to `pot_cont_bdd_of_straddle` when `g ∈ L^{q₁} ∩ L^∞` (`1 < q₁ < n / α`). -/
private lemma pot_cont_bdd_of_memLp_top [NeZero n] {α q₁ : ℝ}
    (hα0 : 0 < α) (_hαn : α < n) (hq₁1 : 1 < q₁) (hq₁ : q₁ < n / α)
    {g : Space n → ℝ} (hg₁ : MemLp g (ENNReal.ofReal q₁) volume) (hg_top : MemLp g ∞ volume) :
    Continuous (pot ((n : ℝ) - α) g) ∧
    (∀ x, Integrable (fun y => riesz ((n : ℝ) - α) x y * g y)) ∧
    MemLp (pot ((n : ℝ) - α) g) ∞ volume := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  let l : ℝ := (n : ℝ) - α
  have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁1
  let p₁ := q₁ / (q₁ - 1)
  have hp₁1 : 1 < p₁ := by dsimp only [p₁]; rw [one_lt_div (sub_pos.mpr hq₁1)]; linarith
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁1
  have hlp₁ : (n : ℝ) < l * p₁ := by
    have h1 : α / n < 1 / q₁ := by rw [div_lt_div_iff₀ hn hq₁0]; linarith [(lt_div_iff₀ hα0).mp hq₁]
    have h2 : 1 / p₁ < l / n := by
      have hp1i : 1 / p₁ = 1 - 1 / q₁ := by dsimp only [p₁]; field_simp [hq₁0.ne', (sub_pos.mpr hq₁1).ne']
      rw [hp1i]; dsimp only [l]; rw [sub_div, div_self hn.ne']; linarith
    have := (div_lt_div_iff₀ hp₁0 hn).mp h2; linarith
  have : Fact (1 ≤ ENNReal.ofReal p₁) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₁1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q₁) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq₁1.le⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal p₁) (ENNReal.ofReal q₁) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hp₁0, ← ENNReal.ofReal_inv_of_pos hq₁0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]
    have : p₁⁻¹ + q₁⁻¹ = 1 := by dsimp only [p₁]; field_simp [hq₁0.ne', (sub_pos.mpr hq₁1).ne']; ring
    rw [this, ENNReal.ofReal_one]
  have hball1 : MemLp ((ball (0 : Space n) 1).indicator (fun y => ‖y‖ ^ (-l))) 1 volume := by
    rw [← ENNReal.ofReal_one]
    exact ball_kernel_memLp one_pos (by dsimp only [l]; linarith)
  obtain ⟨hc1, hi1, B1, hB1, hb1⟩ :=
    conv_cont_bdd ENNReal.ofReal_ne_top (compl_ball_kernel_memLp hp₁0 hlp₁) hg₁
  obtain ⟨hc2, hi2, B2, hB2, hb2⟩ :=
    conv_cont_bdd ENNReal.one_ne_top hball1 hg_top
  have hsplit : ∀ x y, riesz l x y * g y =
      (ball (0 : Space n) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y +
      (ball (0 : Space n) 1).indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y := by
    intro x y
    by_cases h : x - y ∈ ball (0 : Space n) 1
    · simp [riesz, indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.mpr h)]
    · simp [riesz, indicator_of_notMem h, indicator_of_mem (mem_compl h)]
  have hint : ∀ x, Integrable (fun y => riesz l x y * g y) := fun x =>
    ((hi1 x).add (hi2 x)).congr (.of_forall fun y => (hsplit x y).symm)
  have hpot_eq : pot l g = fun x =>
      (∫ y, (ball (0 : Space n) 1)ᶜ.indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y) +
      (∫ y, (ball (0 : Space n) 1).indicator (fun z => ‖z‖ ^ (-l)) (x - y) * g y) := by
    funext x; unfold pot; rw [← integral_add (hi1 x) (hi2 x)]
    exact integral_congr_ae (.of_forall (hsplit x))
  rw [hpot_eq]
  refine ⟨hc1.add hc2, hint, memLp_top_of_bound (hc1.add hc2).aestronglyMeasurable (B1 + B2)
    (.of_forall fun x => (norm_add_le _ _).trans (add_le_add (hb1 x) (hb2 x)))⟩

/-- From `MemLp z.1 (ENNReal.ofReal (1/(E.P+1) - δ)⁻¹)` with `δ > 0`, finite iteration of HLS
reaches `MemLp U ∞`, `MemLp V ∞`, and everywhere-positive continuous representatives. -/
private lemma unweighted_bootstrap_cont [NeZero n] (E : Exponents n)
    (hβ : E.β = 0) (hγ : E.γ = 0) {z : Pair n} (hz : E.solves z)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / (E.P + 1))
    (hinit : MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - δ₀)⁻¹) volume) :
    ∃ U V : Space n → ℝ,
      z.1 =ᵐ[volume] U ∧ z.2 =ᵐ[volume] V ∧
      Continuous U ∧ Continuous V ∧
      (∀ x, 0 < U x) ∧ (∀ x, 0 < V x) ∧
      MemLp U ∞ volume ∧ MemLp V ∞ volume ∧
      MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * V y ^ E.Q)) ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * U y ^ E.P)) ∧
      (∀ x, U x = pot ((n : ℝ) - E.α) (fun y => V y ^ E.Q) x) ∧
      (∀ x, V x = pot ((n : ℝ) - E.α) (fun y => U y ^ E.P) x) ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U := by
  have ha := E.admissible
  have hid := Riesz.steinWeiss ha
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hPQ : 1 < E.P * E.Q := E.product
  have hP1_pos : 0 < E.P + 1 := by positivity
  have hQ1_pos : 0 < E.Q + 1 := by positivity
  have hpr : E.p * E.P = E.P + 1 := by
    have : 0 < E.p - 1 := sub_pos.mpr hp1; unfold Exponents.P; field_simp; ring
  have hqr : E.r * E.Q = E.Q + 1 := by
    have : 0 < E.r - 1 := sub_pos.mpr hr1; unfold Exponents.Q; field_simp; ring
  have h1p : 1 / E.p - E.α / n = 1 / (E.Q + 1) := by
    have hhyp := ha.hyperbola; rw [hβ, hγ, zero_add, zero_add] at hhyp
    have h1r' : 1 / E.r = E.Q / (E.Q + 1) := by
      have : E.r = (E.Q + 1) / E.Q := eq_div_of_mul_eq hQ0.ne' hqr
      rw [this]; field_simp [hQ0.ne', hQ1_pos.ne']
    have hfrac : ((n : ℝ) - E.α) / n = 1 - E.α / n := by field_simp [hn.ne']
    rw [h1r', hfrac] at hhyp
    have : 1 - E.Q / (E.Q + 1) = 1 / (E.Q + 1) := by field_simp [hQ1_pos.ne']; ring
    linarith
  have h1r : 1 / E.r - E.α / n = 1 / (E.P + 1) := by
    have hhyp := ha.hyperbola; rw [hβ, hγ, zero_add, zero_add] at hhyp
    have h1p' : 1 / E.p = E.P / (E.P + 1) := by
      have : E.p = (E.P + 1) / E.P := eq_div_of_mul_eq hP0.ne' hpr
      rw [this]; field_simp [hP0.ne', hP1_pos.ne']
    have hfrac : ((n : ℝ) - E.α) / n = 1 - E.α / n := by field_simp [hn.ne']
    rw [h1p', hfrac] at hhyp
    have : 1 - E.P / (E.P + 1) = 1 / (E.P + 1) := by field_simp [hP1_pos.ne']; ring
    linarith
  have hp_lt_na : E.p < n / E.α := by
    rw [lt_div_iff₀ ha.order]
    have h1 : E.α / n < 1 / E.p := by linarith [div_pos one_pos hQ1_pos]
    have := (div_lt_div_iff₀ hn hp0).mp h1; linarith
  have hr_lt_na : E.r < n / E.α := by
    rw [lt_div_iff₀ ha.order]
    have h1 : E.α / n < 1 / E.r := by linarith [div_pos one_pos hP1_pos]
    have := (div_lt_div_iff₀ hn hr0).mp h1; linarith
  let l : ℝ := (n : ℝ) - E.α
  -- Helper: finish once `z.1` or `z.2` is `MemLp _ ∞` (or straddles `n / α`)
  have finish_from_V_top : MemLp z.2 ∞ volume →
      ∃ U V : Space n → ℝ,
        z.1 =ᵐ[volume] U ∧ z.2 =ᵐ[volume] V ∧
        Continuous U ∧ Continuous V ∧
        (∀ x, 0 < U x) ∧ (∀ x, 0 < V x) ∧
        MemLp U ∞ volume ∧ MemLp V ∞ volume ∧
        MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
        (∀ x, Integrable (fun y => riesz l x y * V y ^ E.Q)) ∧
        (∀ x, Integrable (fun y => riesz l x y * U y ^ E.P)) ∧
        (∀ x, U x = pot l (fun y => V y ^ E.Q) x) ∧
        (∀ x, V x = pot l (fun y => U y ^ E.P) x) ∧
        MovingPlanes.Row l 0 0 E.Q U V ∧ MovingPlanes.Row l 0 0 E.P V U := by
    intro hv_top
    have hvQ_r : MemLp (fun y => z.2 y ^ E.Q) (ENNReal.ofReal E.r) volume := by
      refine (memLp_norm_rpow_exact hr0 hQ0 (hqr ▸ hz.2.2.1)).1.ae_eq ?_
      filter_upwards [hz.1] with y hy; rw [Real.norm_of_nonneg hy.2.le]
    have hvQ_top : MemLp (fun y => z.2 y ^ E.Q) ∞ volume := by
      obtain ⟨c, hc⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (by simpa [eLpNorm_exponent_top] using hv_top.2)
      refine memLp_top_of_bound hvQ_r.1 ((c : ℝ) ^ E.Q) ?_
      filter_upwards [hz.1, hc] with y hy hcy
      have hle : z.2 y ≤ c := by
        have h1 : ‖z.2 y‖ ≤ (c : ℝ) := by exact_mod_cast hcy
        rwa [Real.norm_of_nonneg hy.2.le] at h1
      rw [Real.norm_of_nonneg (rpow_nonneg hy.2.le _)]
      exact rpow_le_rpow hy.2.le hle hQ0.le
    obtain ⟨hUc, hUi, hU_top⟩ := pot_cont_bdd_of_memLp_top ha.order ha.subdim hr1 hr_lt_na hvQ_r hvQ_top
    let U : Space n → ℝ := pot l (fun y => z.2 y ^ E.Q)
    have hU_ae : z.1 =ᵐ[volume] U := by
      filter_upwards [hz.2.2.2.1] with x hx
      rw [hx]; unfold Exponents.potential U pot
      rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
      exact integral_congr_ae (.of_forall fun y => by simp [l])
    have hUP_p : MemLp (fun x => U x ^ E.P) (ENNReal.ofReal E.p) volume := by
      refine (memLp_norm_rpow_exact hp0 hP0 (hpr ▸ (hz.2.1.ae_eq hU_ae))).1.ae_eq ?_
      filter_upwards [hz.1, hU_ae] with x hx hux; rw [← hux, Real.norm_of_nonneg hx.1.le]
    have hUP_top : MemLp (fun x => U x ^ E.P) ∞ volume := by
      obtain ⟨c, hc⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (by simpa [eLpNorm_exponent_top] using hU_top.2)
      refine memLp_top_of_bound hUP_p.1 ((c : ℝ) ^ E.P) ?_
      filter_upwards [hz.1, hU_ae, hc] with x hx hux hcx
      have hpos : 0 < U x := hux ▸ hx.1
      have hle : U x ≤ c := by
        have h1 : ‖U x‖ ≤ (c : ℝ) := by exact_mod_cast hcx
        rwa [Real.norm_of_nonneg hpos.le] at h1
      rw [Real.norm_of_nonneg (rpow_nonneg hpos.le _)]
      exact rpow_le_rpow hpos.le hle hP0.le
    obtain ⟨hVc, hVi, hV_top⟩ := pot_cont_bdd_of_memLp_top ha.order ha.subdim hp1 hp_lt_na hUP_p hUP_top
    let V : Space n → ℝ := pot l (fun x => U x ^ E.P)
    have hV_ae : z.2 =ᵐ[volume] V := by
      filter_upwards [hz.2.2.2.2] with y hy
      rw [hy]; unfold Exponents.potential V pot
      rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
      refine integral_congr_ae ?_
      filter_upwards [hU_ae] with x hux
      rw [rpow_zero, mul_one, hux]
    have hU_pos : ∀ x, 0 < U x := fun x => by
      have hp_ae : ∀ᵐ y, 0 < riesz l x y * z.2 y ^ E.Q := by
        filter_upwards [hz.1, volume.ae_ne x] with y hy hxy
        exact mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) _)
          (rpow_pos_of_pos hy.2 _)
      exact (integral_pos_iff_support_of_nonneg_ae (hp_ae.mono fun _ h => h.le) (hUi x)).mpr
        ((measure_ball_pos volume x one_pos).trans_le (measure_mono_ae (hp_ae.mono fun _ h _ => h.ne')))
    have hV_pos : ∀ x, 0 < V x := fun x => by
      have hp_ae : ∀ᵐ y, 0 < riesz l x y * U y ^ E.P := by
        filter_upwards [volume.ae_ne x] with y hxy
        exact mul_pos (rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) _)
          (rpow_pos_of_pos (hU_pos y) _)
      exact (integral_pos_iff_support_of_nonneg_ae (hp_ae.mono fun _ h => h.le) (hVi x)).mpr
        ((measure_ball_pos volume x one_pos).trans_le (measure_mono_ae (hp_ae.mono fun _ h _ => h.ne')))
    have hUiV : ∀ x, Integrable (fun y => riesz l x y * V y ^ E.Q) := fun x =>
      (hUi x).congr (hV_ae.mono fun y hy => by simp [l, hy])
    have hUeqV : ∀ x, U x = pot l (fun y => V y ^ E.Q) x := fun x => by
      unfold U pot; exact integral_congr_ae (hV_ae.mono fun y hy => by simp [hy])
    have hVeqU : ∀ x, V x = pot l (fun y => U y ^ E.P) x := fun _ => rfl
    have hrowU : MovingPlanes.Row l 0 0 E.Q U V := fun x _ => by
      rw [neg_zero, rpow_zero, one_mul]; unfold U pot MovingPlanes.X MovingPlanes.source
      refine integral_congr_ae ?_
      filter_upwards [hV_ae] with y hy
      rw [neg_zero, rpow_zero, one_mul, hy]
    have hrowV : MovingPlanes.Row l 0 0 E.P V U := fun x _ => by
      rw [neg_zero, rpow_zero, one_mul]; unfold V pot MovingPlanes.X MovingPlanes.source
      exact integral_congr_ae (.of_forall fun y => by simp)
    exact ⟨U, V, hU_ae, hV_ae, hUc, hVc, hU_pos, hV_pos, hU_top, hV_top,
      ⟨fun x _ => hU_pos x, hUc.measurable, fun x _ => hUc.continuousAt⟩,
      ⟨fun x _ => hV_pos x, hVc.measurable, fun x _ => hVc.continuousAt⟩,
      hUiV, hVi, hUeqV, hVeqU, hrowU, hrowV⟩
  have finish_from_U_straddle : ∀ {δ : ℝ}, 0 < δ → δ < 1 / (E.P + 1) →
      1 / (E.P * (E.Q + 1)) < δ →
      MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - δ)⁻¹) volume →
      MemLp z.2 ∞ volume := by
    intro δ _ hδlt hδbig hmem
    let s := (1 / (E.P + 1) - δ)⁻¹
    have hs0 : 0 < s := inv_pos.mpr (by linarith)
    have hq2_gt : n / E.α < s / E.P := by
      rw [div_lt_div_iff₀ ha.order hP0]
      have h1 : 1 / (s / E.P) < E.α / n := by
        rw [one_div, inv_div]; dsimp only [s]; rw [div_inv_eq_mul, mul_sub]
        have hP_mul : E.P * (1 / (E.P + 1)) = 1 / E.p := by
          have : E.p = (E.P + 1) / E.P := eq_div_of_mul_eq hP0.ne' hpr
          rw [this]; field_simp [hP0.ne', hP1_pos.ne']
        have hPδ : 1 / (E.Q + 1) < E.P * δ := by
          have := (div_lt_iff₀ (mul_pos hP0 hQ1_pos)).mp hδbig
          rw [div_lt_iff₀ hQ1_pos]; linarith
        linarith
      have h2 := (div_lt_div_iff₀ (div_pos hs0 hP0) hn).mp h1
      have h3 := mul_lt_mul_of_pos_right h2 hP0
      rw [one_mul, mul_assoc, div_mul_cancel₀ s hP0.ne'] at h3
      linarith
    have hUP_p : MemLp (fun x => z.1 x ^ E.P) (ENNReal.ofReal E.p) volume := by
      refine (memLp_norm_rpow_exact hp0 hP0 (hpr ▸ hz.2.1)).1.ae_eq ?_
      filter_upwards [hz.1] with x hx; rw [Real.norm_of_nonneg hx.1.le]
    have hUP_q2 : MemLp (fun x => z.1 x ^ E.P) (ENNReal.ofReal (s / E.P)) volume := by
      have hmem' : MemLp z.1 (ENNReal.ofReal (s / E.P * E.P)) volume := by
        rw [div_mul_cancel₀ s hP0.ne']; exact hmem
      refine (memLp_norm_rpow_exact (div_pos hs0 hP0) hP0 hmem').1.ae_eq ?_
      filter_upwards [hz.1] with x hx; rw [Real.norm_of_nonneg hx.1.le]
    have hV_top := (pot_cont_bdd_of_straddle ha.order ha.subdim hp1 hp_lt_na hq2_gt hUP_p hUP_q2).2.2
    refine hV_top.ae_eq ?_
    filter_upwards [hz.2.2.2.2] with y hy
    rw [hy]; unfold Exponents.potential pot
    rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
    exact integral_congr_ae (.of_forall fun x => by simp)
  have finish_from_V_straddle : ∀ {δ : ℝ}, 0 < δ → δ < 1 / (E.Q + 1) →
      1 / (E.Q * (E.P + 1)) < δ →
      MemLp z.2 (ENNReal.ofReal (1 / (E.Q + 1) - δ)⁻¹) volume →
      MemLp z.2 ∞ volume := by
    intro δ _ hδlt hδbig hmem
    let t := (1 / (E.Q + 1) - δ)⁻¹
    have ht0 : 0 < t := inv_pos.mpr (by linarith)
    have hq2_gt : n / E.α < t / E.Q := by
      rw [div_lt_div_iff₀ ha.order hQ0]
      have h1 : 1 / (t / E.Q) < E.α / n := by
        rw [one_div, inv_div]; dsimp only [t]; rw [div_inv_eq_mul, mul_sub]
        have hQ_mul : E.Q * (1 / (E.Q + 1)) = 1 / E.r := by
          have : E.r = (E.Q + 1) / E.Q := eq_div_of_mul_eq hQ0.ne' hqr
          rw [this]; field_simp [hQ0.ne', hQ1_pos.ne']
        have hQδ : 1 / (E.P + 1) < E.Q * δ := by
          have := (div_lt_iff₀ (mul_pos hQ0 hP1_pos)).mp hδbig
          rw [div_lt_iff₀ hP1_pos]; linarith
        linarith
      have h2 := (div_lt_div_iff₀ (div_pos ht0 hQ0) hn).mp h1
      have h3 := mul_lt_mul_of_pos_right h2 hQ0
      rw [one_mul, mul_assoc, div_mul_cancel₀ t hQ0.ne'] at h3
      linarith
    have hVQ_r : MemLp (fun y => z.2 y ^ E.Q) (ENNReal.ofReal E.r) volume := by
      refine (memLp_norm_rpow_exact hr0 hQ0 (hqr ▸ hz.2.2.1)).1.ae_eq ?_
      filter_upwards [hz.1] with y hy; rw [Real.norm_of_nonneg hy.2.le]
    have hVQ_q2 : MemLp (fun y => z.2 y ^ E.Q) (ENNReal.ofReal (t / E.Q)) volume := by
      have hmem' : MemLp z.2 (ENNReal.ofReal (t / E.Q * E.Q)) volume := by
        rw [div_mul_cancel₀ t hQ0.ne']; exact hmem
      refine (memLp_norm_rpow_exact (div_pos ht0 hQ0) hQ0 hmem').1.ae_eq ?_
      filter_upwards [hz.1] with y hy; rw [Real.norm_of_nonneg hy.2.le]
    have hU_top : MemLp z.1 ∞ volume := by
      refine (pot_cont_bdd_of_straddle ha.order ha.subdim hr1 hr_lt_na hq2_gt hVQ_r hVQ_q2).2.2.ae_eq ?_
      filter_upwards [hz.2.2.2.1] with x hx
      rw [hx]; unfold Exponents.potential pot
      rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
      exact integral_congr_ae (.of_forall fun y => by simp)
    have hUP_p : MemLp (fun x => z.1 x ^ E.P) (ENNReal.ofReal E.p) volume := by
      refine (memLp_norm_rpow_exact hp0 hP0 (hpr ▸ hz.2.1)).1.ae_eq ?_
      filter_upwards [hz.1] with x hx; rw [Real.norm_of_nonneg hx.1.le]
    have hUP_top : MemLp (fun x => z.1 x ^ E.P) ∞ volume := by
      obtain ⟨c, hc⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (by simpa [eLpNorm_exponent_top] using hU_top.2)
      refine memLp_top_of_bound hUP_p.1 ((c : ℝ) ^ E.P) ?_
      filter_upwards [hz.1, hc] with x hx hcx
      have hle : z.1 x ≤ c := by
        have h1 : ‖z.1 x‖ ≤ (c : ℝ) := by exact_mod_cast hcx
        rwa [Real.norm_of_nonneg hx.1.le] at h1
      rw [Real.norm_of_nonneg (rpow_nonneg hx.1.le _)]
      exact rpow_le_rpow hx.1.le hle hP0.le
    refine (pot_cont_bdd_of_memLp_top ha.order ha.subdim hp1 hp_lt_na hUP_p hUP_top).2.2.ae_eq ?_
    filter_upwards [hz.2.2.2.2] with y hy
    rw [hy]; unfold Exponents.potential pot
    rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
    exact integral_congr_ae (.of_forall fun x => by simp)
  -- Monotone boost factor `γ = η² * PQ > 1`
  let η : ℝ := (1 + (E.P * E.Q)⁻¹) / 2
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η < 1 := by
    dsimp only [η]
    have : (E.P * E.Q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hPQ
    linarith
  let γ : ℝ := η ^ 2 * (E.P * E.Q)
  have hγ1 : 1 < γ := by
    dsimp only [γ, η]
    have hPQ0 : 0 < E.P * E.Q := zero_lt_one.trans hPQ
    have hid' : ((1 + (E.P * E.Q)⁻¹) / 2) ^ 2 * (E.P * E.Q) - 1 =
        (E.P * E.Q - 1) ^ 2 / (4 * (E.P * E.Q)) := by
      field_simp [hPQ0.ne']; ring
    have hpos : 0 < (E.P * E.Q - 1) ^ 2 / (4 * (E.P * E.Q)) :=
      div_pos (sq_pos_of_pos (sub_pos.mpr hPQ)) (by positivity)
    linarith
  -- Inductive step: either `z.2 ∈ L^∞` already, or we multiply `δ` by `γ > 1`
  have hstep : ∀ k : ℕ, MemLp z.2 ∞ volume ∨
      (γ ^ k * δ₀ < 1 / (E.P + 1) ∧
        MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - γ ^ k * δ₀)⁻¹) volume) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using And.intro hδ₀_lt hinit)
    | succ k ih =>
      rcases ih with hv | ⟨hdk_lt, hdk_mem⟩
      · exact Or.inl hv
      let d := γ ^ k * δ₀
      have hd0 : 0 < d := mul_pos (pow_pos (zero_lt_one.trans hγ1) _) hδ₀
      by_cases hbigU : 1 / (E.P * (E.Q + 1)) < d
      · exact Or.inl (finish_from_U_straddle hd0 hdk_lt hbigU hdk_mem)
      push Not at hbigU
      -- Shrink `d` to `d₁ = η * d` so `E.P * d₁ < 1 / (E.Q + 1)` strictly
      let d₁ := η * d
      have hd₁0 : 0 < d₁ := mul_pos hη0 hd0
      have hd₁_lt_d : d₁ < d := mul_lt_of_lt_one_left hd0 hη1
      have hd₁_mem : MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - d₁)⁻¹) volume := by
        refine memLp_between hP1_pos ?_ ?_ hz.2.1 hdk_mem
        · conv_lhs => rw [← inv_inv (E.P + 1)]
          exact (inv_le_inv₀ (inv_pos.mpr hP1_pos) (by linarith)).mpr (by rw [one_div]; linarith)
        · exact inv_le_inv₀ (by linarith) (by linarith) |>.mpr (by linarith)
      -- Apply HLS to `z.1^P` to lift `z.2` to `dV = E.P * d₁`
      let dV := E.P * d₁
      have hdV0 : 0 < dV := mul_pos hP0 hd₁0
      have hdV_lt : dV < 1 / (E.Q + 1) := by
        have hle : E.P * d ≤ 1 / (E.Q + 1) := by
          rw [le_div_iff₀ hQ1_pos]
          have := (le_div_iff₀ (mul_pos hP0 hQ1_pos)).mp hbigU
          linarith
        calc
          E.P * (η * d) = η * (E.P * d) := by ring
          _ < 1 * (E.P * d) := mul_lt_mul_of_pos_right hη1 (mul_pos hP0 hd0)
          _ ≤ 1 / (E.Q + 1) := by linarith
      have hdV_mem : MemLp z.2 (ENNReal.ofReal (1 / (E.Q + 1) - dV)⁻¹) volume := by
        let s' := (1 / (E.P + 1) - d₁)⁻¹
        have hs'0 : 0 < s' := inv_pos.mpr (by linarith)
        let q₁' := s' / E.P
        have hq₁'_inv : 1 / q₁' = 1 / E.p - dV := by
          dsimp only [q₁', s', dV]
          rw [one_div, inv_div, div_inv_eq_mul, mul_sub]
          have : E.P * (1 / (E.P + 1)) = 1 / E.p := by
            have : E.p = (E.P + 1) / E.P := eq_div_of_mul_eq hP0.ne' hpr
            rw [this]; field_simp [hP0.ne', hP1_pos.ne']
          rw [this]
        have hq₁'1 : 1 < q₁' := by
          rw [← div_lt_one (div_pos hs'0 hP0), hq₁'_inv]
          have : 1 / E.p < 1 := (div_lt_one hp0).mpr hp1
          linarith
        have ht'0 : 0 < (1 / (E.Q + 1) - dV)⁻¹ := inv_pos.mpr (sub_pos.mpr hdV_lt)
        have hrel' : 1 / (1 / (E.Q + 1) - dV)⁻¹ = 1 / q₁' - E.α / n := by
          rw [one_div, inv_inv, hq₁'_inv]; linarith
        obtain ⟨_, _, hbd⟩ := hls_real ha.order ha.subdim hq₁'1 ht'0 hrel'
        have hd₁_mem' : MemLp z.1 (ENNReal.ofReal (q₁' * E.P)) volume := by
          rwa [div_mul_cancel₀ s' hP0.ne']
        have hz1P : MemLp (fun x => z.1 x ^ E.P) (ENNReal.ofReal q₁') volume := by
          refine (memLp_norm_rpow_exact (div_pos hs'0 hP0) hP0 hd₁_mem').1.ae_eq ?_
          filter_upwards [hz.1] with x hx; rw [Real.norm_of_nonneg hx.1.le]
        refine (hbd hz1P).2.1.ae_eq ?_
        filter_upwards [hz.2.2.2.2] with y hy
        rw [hy]; unfold Exponents.potential pot
        rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
        exact integral_congr_ae (.of_forall fun x => by simp)
      by_cases hbigV : 1 / (E.Q * (E.P + 1)) < dV
      · exact Or.inl (finish_from_V_straddle hdV0 hdV_lt hbigV hdV_mem)
      push Not at hbigV
      -- Shrink `dV` to `d₂ = η * dV` so `E.Q * d₂ = γ * d < 1 / (E.P + 1)` strictly
      let d₂ := η * dV
      have hd₂0 : 0 < d₂ := mul_pos hη0 hdV0
      have hd₂_lt : d₂ < dV := mul_lt_of_lt_one_left hdV0 hη1
      have hd₂_mem : MemLp z.2 (ENNReal.ofReal (1 / (E.Q + 1) - d₂)⁻¹) volume := by
        refine memLp_between hQ1_pos ?_ ?_ hz.2.2.1 hdV_mem
        · conv_lhs => rw [← inv_inv (E.Q + 1)]
          exact (inv_le_inv₀ (inv_pos.mpr hQ1_pos) (by linarith)).mpr (by rw [one_div]; linarith)
        · exact inv_le_inv₀ (by linarith) (by linarith) |>.mpr (by linarith)
      have hnext_eq : E.Q * d₂ = γ ^ (k + 1) * δ₀ := by
        dsimp only [d₂, dV, d₁, d, γ]; rw [pow_succ']; ring
      have hnext_lt : γ ^ (k + 1) * δ₀ < 1 / (E.P + 1) := by
        rw [← hnext_eq]
        have hle : E.Q * dV ≤ 1 / (E.P + 1) := by
          rw [le_div_iff₀ hP1_pos]
          have := (le_div_iff₀ (mul_pos hQ0 hP1_pos)).mp hbigV
          linarith
        calc
          E.Q * (η * dV) = η * (E.Q * dV) := by ring
          _ < 1 * (E.Q * dV) := mul_lt_mul_of_pos_right hη1 (mul_pos hQ0 hdV0)
          _ ≤ 1 / (E.P + 1) := by linarith
      refine Or.inr ⟨hnext_lt, ?_⟩
      let t' := (1 / (E.Q + 1) - d₂)⁻¹
      have ht'0 : 0 < t' := inv_pos.mpr (by linarith)
      let q₂' := t' / E.Q
      have hq₂'_inv : 1 / q₂' = 1 / E.r - γ ^ (k + 1) * δ₀ := by
        rw [← hnext_eq]; dsimp only [q₂', t']
        rw [one_div, inv_div, div_inv_eq_mul, mul_sub]
        have : E.Q * (1 / (E.Q + 1)) = 1 / E.r := by
          have : E.r = (E.Q + 1) / E.Q := eq_div_of_mul_eq hQ0.ne' hqr
          rw [this]; field_simp [hQ0.ne', hQ1_pos.ne']
        rw [this]
      have hq₂'1 : 1 < q₂' := by
        rw [← div_lt_one (div_pos ht'0 hQ0), hq₂'_inv]
        have : 1 / E.r < 1 := (div_lt_one hr0).mpr hr1
        linarith [mul_pos (pow_pos (zero_lt_one.trans hγ1) (k + 1)) hδ₀]
      have hs''0 : 0 < (1 / (E.P + 1) - γ ^ (k + 1) * δ₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hnext_lt)
      have hrel'' : 1 / (1 / (E.P + 1) - γ ^ (k + 1) * δ₀)⁻¹ = 1 / q₂' - E.α / n := by
        rw [one_div, inv_inv, hq₂'_inv]; linarith
      obtain ⟨_, _, hbd⟩ := hls_real ha.order ha.subdim hq₂'1 hs''0 hrel''
      have hd₂_mem' : MemLp z.2 (ENNReal.ofReal (q₂' * E.Q)) volume := by
        rwa [div_mul_cancel₀ t' hQ0.ne']
      have hz2Q : MemLp (fun y => z.2 y ^ E.Q) (ENNReal.ofReal q₂') volume := by
        refine (memLp_norm_rpow_exact (div_pos ht'0 hQ0) hQ0 hd₂_mem').1.ae_eq ?_
        filter_upwards [hz.1] with y hy; rw [Real.norm_of_nonneg hy.2.le]
      refine (hbd hz2Q).2.1.ae_eq ?_
      filter_upwards [hz.2.2.2.1] with x hx
      rw [hx]; unfold Exponents.potential pot
      rw [hβ, hγ, neg_zero, rpow_zero, one_mul]
      exact integral_congr_ae (.of_forall fun y => by simp)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 / (E.P + 1)) / δ₀) hγ1
  have hge : 1 / (E.P + 1) ≤ γ ^ k * δ₀ := ((div_lt_iff₀ hδ₀).mp hk).le
  rcases hstep k with hv_top | ⟨hlt, _⟩
  · exact finish_from_V_top hv_top
  · exact absurd hlt (not_lt_of_ge hge)

/-- **Unweighted critical regularity lifting (`β = γ = 0`)**: every positive finite-energy solution
`E.solves z` has globally continuous, globally bounded, everywhere strictly positive pointwise
representatives `(U, V)` solving the coefficient-one unweighted HLS integral system. -/
theorem regular_of_solves_unweighted (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    {z : Pair n} (hz : E.solves z) :
    ∃ U V : Space n → ℝ,
      z.1 =ᵐ[volume] U ∧ z.2 =ᵐ[volume] V ∧
      Continuous U ∧ Continuous V ∧
      (∀ x, 0 < U x) ∧ (∀ x, 0 < V x) ∧
      MemLp U ∞ volume ∧ MemLp V ∞ volume ∧
      MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * V y ^ E.Q)) ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * U y ^ E.P)) ∧
      (∀ x, U x = pot ((n : ℝ) - E.α) (fun y => V y ^ E.Q) x) ∧
      (∀ x, V x = pot ((n : ℝ) - E.α) (fun y => U y ^ E.P) x) ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : 1 < E.P * E.Q := E.product
  have hid := Riesz.steinWeiss E.admissible
  rcases lt_or_ge 1 E.P with hPgt | hPle
  · obtain ⟨δ₀, hδ₀, hδ₀_lt, hinit⟩ := unweighted_contraction_lift E hβ hγ hPgt hz
    exact unweighted_bootstrap_cont E hβ hγ hz hδ₀ hδ₀_lt hinit
  · have hP0 : 0 < E.P := hid.P_pos
    have hQ0 : 0 < E.Q := hid.Q_pos
    have hQgt : 1 < E.Q := by nlinarith
    let E' : Exponents n := ⟨E.α, E.γ, E.β, E.r, E.p, E.admissible.swap⟩
    have hz' : E'.solves (z.2, z.1) :=
      ⟨hz.1.mono fun _ h => h.symm, hz.2.2.1, hz.2.1, hz.2.2.2.2, hz.2.2.2.1⟩
    obtain ⟨δ₀, hδ₀, hδ₀_lt, hinit⟩ := unweighted_contraction_lift E' hγ hβ hQgt hz'
    obtain ⟨V, U, hVae, hUae, hVc, hUc, hVpos, hUpos, hV_top, hU_top, hVreg, hUreg,
      hViU, hUiV, hVeqU, hUeqV, hVrow, hUrow⟩ :=
      unweighted_bootstrap_cont E' hγ hβ hz' hδ₀ hδ₀_lt hinit
    exact ⟨U, V, hUae, hVae, hUc, hVc, hUpos, hVpos, hU_top, hV_top, hUreg, hVreg,
      hUiV, hViU, hUeqV, hVeqU, hUrow, hVrow⟩

end UnweightedRegularity

/-! ## Section 2: Unweighted Moving-Plane Centering (`β = γ = 0`) and Extremal Centering -/

section UnweightedMovingPlanes

variable {n : ℕ}

/-- Unweighted bad set for any plane height `m : ℝ` (no `m < 0` or origin-avoidance needed
once `U` is everywhere positive and continuous). -/
def bad0 (e : Space n) (m : ℝ) (U : Space n → ℝ) : Set (Space n) :=
  {x | inner ℝ x e < m ∧ U (reflectMovingPlane e m x) < U x}

/-- Unweighted relative reflection defect on `bad0 e m U`. -/
def defect0 (e : Space n) (m : ℝ) (U : Space n → ℝ) : Space n → ℝ :=
  (bad0 e m U).indicator (fun x => 1 - U (reflectMovingPlane e m x) / U x)

private lemma isOpen_bad0 {e : Space n} {m : ℝ} {U : Space n → ℝ} (hUc : Continuous U) :
    IsOpen (bad0 e m U) := by
  have hrefl : Continuous (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  have hinner : Continuous (fun x : Space n => inner ℝ x e) := by fun_prop
  exact (isOpen_lt hinner continuous_const).inter (isOpen_lt (hUc.comp hrefl) hUc)

private lemma measurableSet_bad0 {e : Space n} {m : ℝ} {U : Space n → ℝ} (hUc : Continuous U) :
    MeasurableSet (bad0 e m U) := (isOpen_bad0 hUc).measurableSet

private lemma measurable_defect0 {e : Space n} {m : ℝ} {U : Space n → ℝ} (hUc : Continuous U) :
    Measurable (defect0 e m U) := by
  have hrefl : Measurable (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  exact (measurable_const.sub ((hUc.measurable.comp hrefl).div hUc.measurable)).indicator
    (measurableSet_bad0 hUc)

private lemma defect0_eq {e : Space n} {m : ℝ} {U : Space n → ℝ} (hUpos : ∀ x, 0 < U x)
    {x : Space n} (hx : inner ℝ x e < m) :
    defect0 e m U x = max (1 - U (reflectMovingPlane e m x) / U x) 0 := by
  unfold defect0
  by_cases h : U (reflectMovingPlane e m x) < U x
  · rw [indicator_of_mem (show x ∈ bad0 e m U from ⟨hx, h⟩),
      max_eq_left (sub_nonneg.mpr ((div_lt_one (hUpos x)).mpr h).le)]
  · rw [indicator_of_notMem (show x ∉ bad0 e m U from fun hb => h hb.2),
      max_eq_right (sub_nonpos.mpr ((one_le_div (hUpos x)).mpr (le_of_not_gt h)))]

private lemma defect0_range {e : Space n} {m : ℝ} {U : Space n → ℝ} (hUpos : ∀ x, 0 < U x)
    (x : Space n) : 0 ≤ defect0 e m U x ∧ defect0 e m U x ≤ 1 := by
  by_cases hx : inner ℝ x e < m
  · rw [defect0_eq hUpos hx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg (hUpos _).le (hUpos _).le)) zero_le_one⟩
  · simp [defect0, indicator_of_notMem (show x ∉ bad0 e m U from fun hb => hx hb.1)]

private lemma finite_energyMeasure_of_memLp {U : Space n → ℝ} {p : ℝ} (hp : 0 < p)
    (hU : MemLp U (ENNReal.ofReal p) volume) :
    IsFiniteMeasure (MovingPlanes.energyMeasure U p) := by
  constructor
  rw [MovingPlanes.energyMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hi := hU.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  have heq : (fun x => ‖U x‖ₑ ^ p) = fun x => ENNReal.ofReal (‖U x‖ ^ p) := by
    funext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

private lemma source0_eq {Q : ℝ} (V : Space n → ℝ) :
    MovingPlanes.source 0 Q V = fun y => V y ^ Q := by
  funext y; simp [MovingPlanes.source]

private lemma X0_eq {l Q : ℝ} {U V : Space n → ℝ}
    (heq : ∀ x, U x = pot l (fun y => V y ^ Q) x) (x : Space n) :
    MovingPlanes.X l 0 Q V x = U x := by
  rw [heq x]; unfold MovingPlanes.X pot; rw [source0_eq]

private lemma row_diff0 [NeZero n] {l Q : ℝ} {e : Space n} {m : ℝ} {U V : Space n → ℝ}
    (he : ‖e‖ = 1) (hl : 0 < l) (hQ : 0 < Q)
    (hVc : Continuous V) (hVpos : ∀ y, 0 < V y)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x)
    {x : Space n} (hx : inner ℝ x e < m) :
    U x - U (reflectMovingPlane e m x) ≤
      max 1 Q * ∫ y, riesz l x y * V y ^ Q * defect0 e m V y := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  obtain ⟨hd, hval⟩ := MovingPlanes.reflection_identity (l := l) (m := m) he (hUi x)
    (hUi (reflectMovingPlane e m x))
  let G := fun y => riesz l x y * V y ^ Q * defect0 e m V y
  have hk (y : Space n) : 0 ≤ riesz l x y := rpow_nonneg (norm_nonneg _) _
  have hnn : 0 ≤ᵐ[volume] G := .of_forall fun y =>
    mul_nonneg (mul_nonneg (hk y) (rpow_pos_of_pos (hVpos y) Q).le) (defect0_range hVpos y).1
  have hiG : Integrable G := by
    refine (hUi x).mono_nonneg ((hUi x).aestronglyMeasurable.mul
      (measurable_defect0 hVc).aestronglyMeasurable) hnn (.of_forall fun y => ?_)
    exact mul_le_of_le_one_right (mul_nonneg (hk y) (rpow_pos_of_pos (hVpos y) Q).le)
      (defect0_range hVpos y).2
  have hq' : 0 ≤ max 1 Q := zero_le_one.trans (le_max_left _ _)
  rw [hUeq x, hUeq (reflectMovingPlane e m x), pot, pot, hval]
  have hsub := setIntegral_le_integral (s := movingHalfSpace e m) hiG hnn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsub hq')
  rw [← integral_const_mul]
  have hplane : ∀ᵐ y ∂volume, y ∉ movingPlane e m := by
    rw [ae_iff]; simpa [movingPlane] using volume_movingPlane_eq_zero he m
  refine integral_mono_ae hd (hiG.integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_movingHalfSpace e m),
    ae_restrict_of_ae hplane, ae_restrict_of_ae (volume.ae_ne x)] with y hym hyp hyx
  have hylt : inner ℝ y e < m := lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hym) hyp
  have hk' : 0 ≤ riesz l x y - riesz l (reflectMovingPlane e m x) y :=
    (rieszDifference_pos (neg_neg_of_pos hl) he hx hylt hyx.symm).le
  have hsrc : V y ^ Q - V (reflectMovingPlane e m y) ^ Q ≤
      max 1 Q * (V y ^ Q * defect0 e m V y) := by
    rw [defect0_eq hVpos hylt]
    have hpow := (le_max_left _ _).trans
      (MovingPlanes.relative_power (div_pos (hVpos (reflectMovingPlane e m y)) (hVpos y)).le hQ)
    rw [div_rpow (hVpos _).le (hVpos _).le] at hpow
    have hVyQ : 0 < V y ^ Q := rpow_pos_of_pos (hVpos y) Q
    calc
      V y ^ Q - V (reflectMovingPlane e m y) ^ Q
        = V y ^ Q * (1 - V (reflectMovingPlane e m y) ^ Q / V y ^ Q) := by field_simp [hVyQ.ne']
      _ ≤ V y ^ Q * (max 1 Q * max (1 - V (reflectMovingPlane e m y) / V y) 0) :=
          mul_le_mul_of_nonneg_left hpow hVyQ.le
      _ = max 1 Q * (V y ^ Q * max (1 - V (reflectMovingPlane e m y) / V y) 0) := by ring
  have hb : riesz l x y - riesz l (reflectMovingPlane e m x) y ≤ riesz l x y :=
    sub_le_self _ (rpow_nonneg (norm_nonneg _) _)
  exact (mul_le_mul_of_nonneg_left hsrc hk').trans
    ((mul_le_mul_of_nonneg_right hb (mul_nonneg hq'
      (mul_nonneg (rpow_pos_of_pos (hVpos y) Q).le (defect0_range hVpos y).1))).trans
      (le_of_eq (by dsimp only [G]; ring)))

private lemma pointwise_defect0 [NeZero n] {l Q : ℝ} {e : Space n} {m : ℝ} {U V : Space n → ℝ}
    (he : ‖e‖ = 1) (hl : 0 < l) (hQ : 0 < Q)
    (hUpos : ∀ x, 0 < U x) (hVc : Continuous V) (hVpos : ∀ y, 0 < V y)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x) (x : Space n) :
    ‖defect0 e m U x‖ ≤
      max 1 Q * ‖(bad0 e m U).indicator (MovingPlanes.averageRow l 0 Q V (defect0 e m V)) x‖ := by
  by_cases h : x ∈ bad0 e m U
  · rw [Real.norm_of_nonneg (defect0_range hUpos x).1, defect0, indicator_of_mem h,
      indicator_of_mem h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _)
      (zero_le_one.trans (le_max_left (1 : ℝ) Q)))
    unfold MovingPlanes.averageRow
    rw [source0_eq, X0_eq hUeq, ← mul_div_assoc, ← div_self (hUpos x).ne', ← sub_div,
      div_self (hUpos x).ne']
    exact div_le_div_of_nonneg_right (row_diff0 he hl hQ hVc hVpos hUi hUeq h.1) (hUpos x).le
  · simp [defect0, h]

/-- Small-set unweighted barrier: for ANY unit direction `e` and ANY plane height `m : ℝ`,
small `μ`-measure of `bad0 e m U` forces weak comparison `U ≤ U ∘ refl` and `V ≤ V ∘ refl`
everywhere on `{⟨x, e⟩ < m}`. -/
private lemma small_weak_unweighted [NeZero n] {l P Q : ℝ} {U V : Space n → ℝ}
    {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : 0 < l) (hP : 0 < P) (hQ : 0 < Q)
    (hUc : Continuous U) (hVc : Continuous V) (hUpos : ∀ x, 0 < U x) (hVpos : ∀ y, 0 < V y)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hVi : ∀ x, Integrable (fun y => riesz l x y * U y ^ P))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x)
    (hVeq : ∀ x, V x = pot l (fun y => U y ^ P) x)
    (hC : MovingPlanes.RestrictionGain l 0 0 P Q U V μ ν) :
    ∃ δ > 0, ∀ e : Space n, ‖e‖ = 1 → ∀ m : ℝ, μ.real (bad0 e m U) < δ →
      ∀ x : Space n, inner ℝ x e < m →
        U x ≤ U (reflectMovingPlane e m x) ∧ V x ≤ V (reflectMovingPlane e m x) := by
  let c := max 1 P * max 1 Q
  have hc : 0 < c := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ, hδ, ht⟩ := hC.small (√c)⁻¹ (by positivity)
  refine ⟨δ, hδ, fun e he m hs => ?_⟩
  obtain ⟨T, hn, hT, hT'⟩ := ht _ _ (measurableSet_bad0 hUc) (measurableSet_bad0 hVc) hs
  have dh : MemLp (defect0 e m U) 2 μ :=
    MemLp.of_bound (measurable_defect0 hUc).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (defect0_range hUpos x).1]; exact (defect0_range hUpos x).2)
  have dk : MemLp (defect0 e m V) 2 ν :=
    MemLp.of_bound (measurable_defect0 hVc).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_of_nonneg (defect0_range hVpos x).1]; exact (defect0_range hVpos x).2)
  have hzero : dh.toLp _ = 0 ∧ dk.toLp _ = 0 := by
    by_contra hnot
    have hne : dh.toLp _ ≠ 0 ∨ dk.toLp _ ≠ 0 := by
      by_cases h1 : dh.toLp _ = 0
      · exact Or.inr fun h2 => hnot ⟨h1, h2⟩
      · exact Or.inl h1
    have hbarr : 1 ≤ c * ‖T‖ ^ 2 := by
      refine MovingPlanes.defect_barrier (P := P) (Q := Q) T _ _ ?_ ?_ hne
      · filter_upwards [dh.coeFn_toLp, hT _ dk (fun y hy => indicator_of_notMem hy _)] with x hx htx
        rw [hx, htx]; exact pointwise_defect0 he hl hQ hUpos hVc hVpos hUi hUeq x
      · filter_upwards [dk.coeFn_toLp, hT' _ dh (fun y hy => indicator_of_notMem hy _)] with x hx htx
        rw [hx, htx]; exact pointwise_defect0 he hl hP hVpos hUc hUpos hVi hVeq x
    have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn (norm_nonneg T) (by decide : 2 ≠ 0)) hc
    rw [inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne'] at hlt
    exact hlt.not_ge hbarr
  have hUae : defect0 e m U =ᵐ[volume] 0 :=
    hC.left.ae_le ((dh.coeFn_toLp.symm.trans (by rw [hzero.1])).trans (Lp.coeFn_zero _ _ _))
  have hVae : defect0 e m V =ᵐ[volume] 0 :=
    hC.right.ae_le ((dk.coeFn_toLp.symm.trans (by rw [hzero.2])).trans (Lp.coeFn_zero _ _ _))
  have hUempty : bad0 e m U = ∅ := by
    refine (isOpen_bad0 hUc).measure_eq_zero_iff (μ := volume) |>.mp ?_
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hUae)
    change ¬ defect0 e m U x = 0
    rw [defect0, indicator_of_mem hx]
    exact sub_ne_zero.mpr ((div_lt_one (hUpos x)).mpr hx.2).ne'
  have hVempty : bad0 e m V = ∅ := by
    refine (isOpen_bad0 hVc).measure_eq_zero_iff (μ := volume) |>.mp ?_
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hVae)
    change ¬ defect0 e m V x = 0
    rw [defect0, indicator_of_mem hx]
    exact sub_ne_zero.mpr ((div_lt_one (hVpos x)).mpr hx.2).ne'
  intro x hx
  constructor
  · by_contra hlt; push Not at hlt
    exact Set.notMem_empty x (hUempty ▸ show x ∈ bad0 e m U from ⟨hx, hlt⟩)
  · by_contra hlt; push Not at hlt
    exact Set.notMem_empty x (hVempty ▸ show x ∈ bad0 e m V from ⟨hx, hlt⟩)

/-- One-sided strict propagation: if `V ≤ V ∘ refl` on `{⟨y, e⟩ < m}` and strict inequality holds
at a single point, then `U < U ∘ refl` everywhere on `{⟨x, e⟩ < m}`. -/
private lemma strict_one_side [NeZero n] {l Q : ℝ} {e : Space n} {m : ℝ} {U V : Space n → ℝ}
    (he : ‖e‖ = 1) (hl : 0 < l) (hQ : 0 < Q)
    (hVc : Continuous V) (hVpos : ∀ y, 0 < V y)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x)
    (hVle : ∀ y, inner ℝ y e < m → V y ≤ V (reflectMovingPlane e m y))
    {y₀ : Space n} (hy₀ : inner ℝ y₀ e < m) (hVlt : V y₀ < V (reflectMovingPlane e m y₀)) :
    ∀ x : Space n, inner ℝ x e < m → U x < U (reflectMovingPlane e m x) := by
  have : Nontrivial (Space n) := ⟨e, 0, norm_ne_zero_iff.mp (by rw [he]; norm_num)⟩
  have hrefl : Continuous (reflectMovingPlane e m) := by unfold reflectMovingPlane; fun_prop
  let S : Set (Space n) := {y | inner ℝ y e < m ∧ V y < V (reflectMovingPlane e m y)}
  have hSopen : IsOpen S := by
    have hinner : Continuous (fun y : Space n => inner ℝ y e) := by fun_prop
    exact (isOpen_lt hinner continuous_const).inter (isOpen_lt hVc (hVc.comp hrefl))
  have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨y₀, hy₀, hVlt⟩
  have hplane : ∀ᵐ y ∂volume, y ∉ movingPlane e m := by
    rw [ae_iff]; simpa [movingPlane] using volume_movingPlane_eq_zero he m
  intro x hx
  obtain ⟨hint, hval⟩ := MovingPlanes.reflection_identity (l := l) (m := m) he (hUi x)
    (hUi (reflectMovingPlane e m x))
  apply sub_neg.mp
  rw [hUeq x, hUeq (reflectMovingPlane e m x), pot, pot, hval, ← neg_pos, ← integral_neg]
  have hnn : 0 ≤ᵐ[volume.restrict (movingHalfSpace e m)]
      fun y => -MovingPlanes.reflectedIntegrand l e m (fun z => V z ^ Q) x y := by
    filter_upwards [ae_restrict_mem (measurableSet_movingHalfSpace e m),
      ae_restrict_of_ae hplane, ae_restrict_of_ae (volume.ae_ne x)] with y hym hyp hyx
    have hylt : inner ℝ y e < m := lt_of_le_of_ne (mem_movingHalfSpace_iff.mp hym) hyp
    have hk := (rieszDifference_pos (neg_neg_of_pos hl) he hx hylt hyx.symm).le
    have hpow := rpow_le_rpow (hVpos y).le (hVle y hylt) hQ.le
    change 0 ≤ -((riesz l x y - riesz l (reflectMovingPlane e m x) y) *
      (V y ^ Q - V (reflectMovingPlane e m y) ^ Q))
    unfold riesz; nlinarith
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint.neg).mpr ?_
  have hsub : S \ {x} ⊆ movingHalfSpace e m := fun y hy =>
    mem_movingHalfSpace_iff.mpr hy.1.1.le
  have hSsub : volume (S \ {x}) = volume S := measure_sdiff_null (measure_singleton x)
  have hpos_r : 0 < (volume.restrict (movingHalfSpace e m)) (S \ {x}) := by
    rw [Measure.restrict_apply (hSopen.measurableSet.diff (measurableSet_singleton x)),
      inter_eq_left.mpr hsub, hSsub]
    exact hSpos
  refine hpos_r.trans_le (measure_mono fun y hy => ?_)
  have hyx : y ≠ x := hy.2
  have hk := rieszDifference_pos (neg_neg_of_pos hl) he hx hy.1.1 hyx.symm
  have hpow := rpow_lt_rpow (hVpos y).le hy.1.2 hQ
  change -((riesz l x y - riesz l (reflectMovingPlane e m x) y) *
    (V y ^ Q - V (reflectMovingPlane e m y) ^ Q)) ≠ 0
  exact (neg_pos.mpr (mul_neg_of_pos_of_neg hk (sub_neg.mpr hpow))).ne'

/-- Strong comparison dichotomy on an unweighted hyperplane `T_{e, m}`: weak comparison on the
half-space forces either exact symmetry or strict inequality everywhere on `{⟨x, e⟩ < m}`. -/
private lemma strong_dichotomy_unweighted [NeZero n] {l P Q : ℝ} {e : Space n} {m : ℝ}
    {U V : Space n → ℝ} (he : ‖e‖ = 1) (hl : 0 < l) (hP : 0 < P) (hQ : 0 < Q)
    (hUc : Continuous U) (hVc : Continuous V) (hUpos : ∀ x, 0 < U x) (hVpos : ∀ y, 0 < V y)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hVi : ∀ x, Integrable (fun y => riesz l x y * U y ^ P))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x)
    (hVeq : ∀ x, V x = pot l (fun y => U y ^ P) x)
    (hle : ∀ x, inner ℝ x e < m →
      U x ≤ U (reflectMovingPlane e m x) ∧ V x ≤ V (reflectMovingPlane e m x)) :
    (∀ x, U (reflectMovingPlane e m x) = U x ∧ V (reflectMovingPlane e m x) = V x) ∨
    (∀ x, inner ℝ x e < m →
      U x < U (reflectMovingPlane e m x) ∧ V x < V (reflectMovingPlane e m x)) := by
  by_cases hsym : ∀ x, U (reflectMovingPlane e m x) = U x ∧ V (reflectMovingPlane e m x) = V x
  · exact Or.inl hsym
  right
  obtain ⟨x₀, hx₀⟩ := not_forall.mp hsym
  have hx₀' : U (reflectMovingPlane e m x₀) ≠ U x₀ ∨ V (reflectMovingPlane e m x₀) ≠ V x₀ :=
    not_and_or.mp hx₀
  have hnot_eq : inner ℝ x₀ e ≠ m := by
    intro hm
    have hfix := reflectMovingPlane_of_mem_movingPlane (mem_movingPlane_iff.mpr hm)
    rw [hfix] at hx₀'
    exact hx₀'.elim (fun h => h rfl) (fun h => h rfl)
  obtain ⟨y₀, hy₀, hneq⟩ : ∃ y₀, inner ℝ y₀ e < m ∧
      (U y₀ < U (reflectMovingPlane e m y₀) ∨ V y₀ < V (reflectMovingPlane e m y₀)) := by
    rcases lt_or_gt_of_ne hnot_eq with hlt | hgt
    · refine ⟨x₀, hlt, ?_⟩
      rcases hx₀' with hU | hV
      · exact Or.inl (lt_of_le_of_ne (hle x₀ hlt).1 (Ne.symm hU))
      · exact Or.inr (lt_of_le_of_ne (hle x₀ hlt).2 (Ne.symm hV))
    · let y₀ := reflectMovingPlane e m x₀
      have hy₀ : inner ℝ y₀ e < m := by
        dsimp only [y₀]; rw [inner_reflectMovingPlane he m x₀]; linarith
      have hyr : reflectMovingPlane e m y₀ = x₀ := reflectMovingPlane_reflectMovingPlane he m x₀
      refine ⟨y₀, hy₀, ?_⟩
      rcases hx₀' with hU | hV
      · exact Or.inl (lt_of_le_of_ne (hle y₀ hy₀).1 (by rwa [hyr]))
      · exact Or.inr (lt_of_le_of_ne (hle y₀ hy₀).2 (by rwa [hyr]))
  rcases hneq with hUlt | hVlt
  · have hVstrict := strict_one_side he hl hP hUc hUpos hVi hVeq (fun y hy => (hle y hy).1) hy₀ hUlt
    have hUstrict := strict_one_side he hl hQ hVc hVpos hUi hUeq (fun y hy => (hle y hy).2)
      hy₀ (hVstrict y₀ hy₀)
    exact fun x hx => ⟨hUstrict x hx, hVstrict x hx⟩
  · have hUstrict := strict_one_side he hl hQ hVc hVpos hUi hUeq (fun y hy => (hle y hy).2) hy₀ hVlt
    have hVstrict := strict_one_side he hl hP hUc hUpos hVi hVeq (fun y hy => (hle y hy).1)
      hy₀ (hUstrict y₀ hy₀)
    exact fun x hx => ⟨hUstrict x hx, hVstrict x hx⟩

/-- A continuous everywhere-positive `L^s` function (`0 < s`) has no nonzero translational period. -/
private lemma no_nonzero_period {U : Space n → ℝ} {s : ℝ} (hs : 0 < s)
    (hUc : Continuous U) (hUpos : ∀ x, 0 < U x) (hUmem : MemLp U (ENNReal.ofReal s) volume)
    {v : Space n} (hper : ∀ x, U (x + v) = U x) : v = 0 := by
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hshift : ∀ k : ℕ, ∀ x : Space n, U (x + (k : ℝ) • v) = U x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc, hper, ih]
  obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.mp (hUc.continuousAt (x := 0))
    (U 0 / 2) (half_pos (hUpos 0))
  let r : ℝ := min r₀ (‖v‖ / 4)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hU_ge : ∀ x ∈ ball (0 : Space n) r, U 0 / 2 ≤ U x := by
    intro x hx
    have hlt := hball (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hi : Integrable (fun x => ‖U x‖ ^ s) volume := by
    have h := hUmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hs.le] at h
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ball ((k : ℝ) • v) r) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : ‖((i : ℝ) - (j : ℝ)) • v‖ = |(i : ℝ) - (j : ℝ)| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h)), neg_sub]
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h))]
        have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    have h3 : ‖v‖ ≤ dist ((i : ℝ) • v) ((j : ℝ) • v) := by
      rw [dist_eq_norm, ← sub_smul, h1]
      exact (one_mul ‖v‖).symm.trans_le (mul_le_mul_of_nonneg_right h2 hvpos.le)
    have htri : dist ((i : ℝ) • v) ((j : ℝ) • v) < 2 * r := by
      have := dist_triangle ((i : ℝ) • v) x ((j : ℝ) • v)
      rw [dist_comm ((i : ℝ) • v) x] at this
      linarith [mem_ball.mp hxi, mem_ball.mp hxj]
    have hrle : r ≤ ‖v‖ / 4 := min_le_right _ _
    linarith
  let c : ℝ := (U 0 / 2) ^ s * volume.real (ball (0 : Space n) r)
  have hcpos : 0 < c :=
    mul_pos (rpow_pos_of_pos (half_pos (hUpos 0)) s)
      (ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne)
  have hball_ge : ∀ k : ℕ, c ≤ ∫ x in ball ((k : ℝ) • v) r, ‖U x‖ ^ s := by
    intro k
    have hmeas_eq : volume.real (ball ((k : ℝ) • v) r) = volume.real (ball (0 : Space n) r) := by
      have hpre : ball ((k : ℝ) • v) r = (fun x : Space n => x - (k : ℝ) • v) ⁻¹' ball 0 r := by
        ext x; simp [mem_ball, dist_eq_norm]
      rw [measureReal_def, measureReal_def, hpre,
        (measurePreserving_sub_right volume ((k : ℝ) • v)).measure_preimage
          measurableSet_ball.nullMeasurableSet]
    calc
      c = ∫ _ in ball ((k : ℝ) • v) r, (U 0 / 2) ^ s := by
            rw [setIntegral_const, smul_eq_mul, hmeas_eq, mul_comm]
      _ ≤ ∫ x in ball ((k : ℝ) • v) r, ‖U x‖ ^ s := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
              measurableSet_ball fun x hx => ?_
            have h0 : x - (k : ℝ) • v ∈ ball (0 : Space n) r := by
              simpa [mem_ball, dist_eq_norm] using mem_ball.mp hx
            have hUx : U x = U (x - (k : ℝ) • v) := by
              have := hshift k (x - (k : ℝ) • v)
              rwa [sub_add_cancel] at this
            rw [Real.norm_of_nonneg (hUpos x).le, hUx]
            exact rpow_le_rpow (half_pos (hUpos 0)).le (hU_ge _ h0) hs.le
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, ‖U x‖ ^ s) / c)
  have hsum : (N : ℝ) * c ≤ ∫ x, ‖U x‖ ^ s := by
    calc
      (N : ℝ) * c = ∑ _k ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in ball ((k : ℝ) • v) r, ‖U x‖ ^ s :=
            Finset.sum_le_sum fun k _ => hball_ge k
      _ = ∫ x in ⋃ k ∈ Finset.range N, ball ((k : ℝ) • v) r, ‖U x‖ ^ s := by
            rw [integral_biUnion_finset _ (fun _ _ => measurableSet_ball)
              (fun i _ j _ hij => hdisj hij) (fun _ _ => hi.integrableOn)]
      _ ≤ ∫ x, ‖U x‖ ^ s :=
            setIntegral_le_integral hi (.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)
  have hlt : ∫ x, ‖U x‖ ^ s < (N : ℝ) * c := (div_lt_iff₀ hcpos).mp hN
  linarith

private lemma reflectMovingPlane_add_right {e : Space n} (m : ℝ) (x x₀ : Space n) :
    reflectMovingPlane e m (x + x₀) = reflectMovingPlane e (m - inner ℝ x₀ e) x + x₀ := by
  unfold reflectMovingPlane
  rw [inner_add_left]
  module

private lemma reflectMovingPlane_neg_arg {e : Space n} (m : ℝ) (x : Space n) :
    -(reflectMovingPlane e m (-x)) = reflectMovingPlane e (-m) x := by
  unfold reflectMovingPlane
  rw [inner_neg_left]
  module

private lemma reflectMovingPlane_comp_shift {e : Space n} (he : ‖e‖ = 1) (m₁ m₂ : ℝ) (x : Space n) :
    reflectMovingPlane e m₂ (reflectMovingPlane e m₁ x) = x + (2 * (m₂ - m₁)) • e := by
  unfold reflectMovingPlane
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  module

/-- Unweighted moving-plane symmetry in a single unit direction `e`, given a small-set barrier
on the `U`-side. -/
private lemma unweighted_plane_symmetry_of_gain [NeZero n] {l P Q : ℝ} {U V : Space n → ℝ}
    {μ ν : Measure (Space n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hl : 0 < l) (hP : 0 < P) (hQ : 0 < Q)
    (hUc : Continuous U) (hVc : Continuous V) (hUpos : ∀ x, 0 < U x) (hVpos : ∀ y, 0 < V y)
    (hUmem : MemLp U (ENNReal.ofReal (P + 1)) volume)
    (hUi : ∀ x, Integrable (fun y => riesz l x y * V y ^ Q))
    (hVi : ∀ x, Integrable (fun y => riesz l x y * U y ^ P))
    (hUeq : ∀ x, U x = pot l (fun y => V y ^ Q) x)
    (hVeq : ∀ x, V x = pot l (fun y => U y ^ P) x)
    (hC : MovingPlanes.RestrictionGain l 0 0 P Q U V μ ν)
    {e : Space n} (he : ‖e‖ = 1) :
    ∃ m₀ : ℝ,
      (∀ x, U (reflectMovingPlane e m₀ x) = U x ∧ V (reflectMovingPlane e m₀ x) = V x) ∧
      (∀ m < m₀, ∀ x, inner ℝ x e < m →
        U x < U (reflectMovingPlane e m x) ∧ V x < V (reflectMovingPlane e m x)) := by
  obtain ⟨δ, hδ, hsmall⟩ := small_weak_unweighted hl hP hQ hUc hVc hUpos hVpos hUi hVi hUeq hVeq hC
  let Good : Set ℝ := {m | ∀ m' ≤ m, ∀ x, inner ℝ x e < m' →
    U x ≤ U (reflectMovingPlane e m' x) ∧ V x ≤ V (reflectMovingPlane e m' x)}
  have hbad_bot : Tendsto (fun m : ℝ => μ.real (bad0 e m U)) atBot (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := (atBot : Filter ℝ))
      (F := fun s : ℝ => (bad0 e s U).indicator (1 : Space n → ℝ)) (f := fun _ => (0 : ℝ)) (fun _ => 1)
      (.of_forall fun s => (measurable_one.indicator (measurableSet_bad0 hUc)).aestronglyMeasurable)
      (.of_forall fun s => .of_forall fun x => by by_cases hx : x ∈ bad0 e s U <;> simp [hx])
      (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_le_atBot (inner ℝ x e)] with s hs
        exact (indicator_of_notMem (fun hb => hb.1.not_ge hs) _).symm))
    simpa only [integral_indicator_one (measurableSet_bad0 hUc), integral_zero] using ht
  have hGood_nonempty : Good.Nonempty := by
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atBot.mp (hbad_bot.eventually (Iio_mem_nhds hδ))
    exact ⟨m₁, fun m' hm' => hsmall e he m' (hm₁ m' hm')⟩
  have hGood_bdd : BddAbove Good := by
    have hP1 : 0 < P + 1 := by positivity
    have hUint : Integrable (fun x => ‖U x‖ ^ (P + 1)) volume := by
      have h := hUmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hP1).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hP1.le] at h
    have hball_pos : 0 < ∫ x in ball (0 : Space n) 1, ‖U x‖ ^ (P + 1) := by
      refine (integral_pos_iff_support_of_nonneg_ae
        (.of_forall fun _ => rpow_nonneg (norm_nonneg _) _) hUint.integrableOn).mpr ?_
      have hsub : ball (0 : Space n) 1 ⊆ Function.support (fun x => ‖U x‖ ^ (P + 1)) := fun x _ =>
        (rpow_pos_of_pos (norm_pos_iff.mpr (hUpos x).ne') _).ne'
      rw [Measure.restrict_apply' measurableSet_ball, inter_eq_right.mpr hsub]
      exact measure_ball_pos volume 0 one_pos
    have hfar_lim : Tendsto (fun m : ℝ => ∫ x in ball ((2 * m) • e) 1, ‖U x‖ ^ (P + 1)) atTop (𝓝 0) := by
      have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := (atTop : Filter ℝ))
        (F := fun m : ℝ => (ball ((2 * m) • e) 1).indicator (fun x => ‖U x‖ ^ (P + 1)))
        (f := fun _ => (0 : ℝ)) (fun x => ‖U x‖ ^ (P + 1))
        (.of_forall fun m => hUint.1.indicator measurableSet_ball)
        (.of_forall fun m => .of_forall fun x => by
          by_cases hx : x ∈ ball ((2 * m) • e) 1
          · rw [indicator_of_mem hx, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          · rw [indicator_of_notMem hx, norm_zero]; exact rpow_nonneg (norm_nonneg _) _)
        hUint (.of_forall fun x => tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop ((‖x‖ + 1) / 2)] with m hm
          have hnot : x ∉ ball ((2 * m) • e) 1 := by
            rw [mem_ball, dist_eq_norm, not_lt]
            have h1 : ‖(2 * m) • e‖ = 2 * m := by
              rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [norm_nonneg x])]
            have h2 := norm_sub_norm_le ((2 * m) • e) x
            rw [norm_sub_rev] at h2; linarith
          exact (indicator_of_notMem hnot _).symm))
      simpa only [integral_indicator measurableSet_ball, integral_zero] using ht
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hfar_lim.eventually (Iio_mem_nhds hball_pos))
    refine ⟨max 1 M, fun m hm => ?_⟩
    by_contra hgt; push Not at hgt
    have hm1 : 1 < m := (le_max_left 1 M).trans_lt hgt
    have hmM : M ≤ m := (le_max_right 1 M).trans hgt.le
    have himg : reflectMovingPlane e m '' ball (0 : Space n) 1 = ball ((2 * m) • e) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_ball, dist_eq_norm] at hx ⊢
        have hr0 : reflectMovingPlane e m 0 = (2 * m) • e := by
          simp [reflectMovingPlane]
        rw [← hr0, norm_reflectMovingPlane_sub_reflectMovingPlane he m x 0]
        exact hx
      · intro hy
        refine ⟨reflectMovingPlane e m y, ?_, reflectMovingPlane_reflectMovingPlane he m y⟩
        rw [mem_ball, dist_eq_norm, sub_zero]
        have hr0 : reflectMovingPlane e m 0 = (2 * m) • e := by
          simp [reflectMovingPlane]
        rw [← sub_zero (reflectMovingPlane e m y), ← reflectMovingPlane_reflectMovingPlane he m 0,
          norm_reflectMovingPlane_sub_reflectMovingPlane he m y _, hr0]
        simpa [mem_ball, dist_eq_norm] using hy
    have hcomp_int : (∫ x in ball (0 : Space n) 1, ‖U (reflectMovingPlane e m x)‖ ^ (P + 1)) =
        ∫ y in ball ((2 * m) • e) 1, ‖U y‖ ^ (P + 1) := by
      rw [← himg]
      exact ((measurePreserving_reflectMovingPlane he m).setIntegral_image_emb
        (measurableEmbedding_reflectMovingPlane he m) (fun y => ‖U y‖ ^ (P + 1))
        (ball (0 : Space n) 1)).symm
    have hle_ball : (∫ x in ball (0 : Space n) 1, ‖U x‖ ^ (P + 1)) ≤
        ∫ x in ball (0 : Space n) 1, ‖U (reflectMovingPlane e m x)‖ ^ (P + 1) := by
      have hUint_r : Integrable (fun x => ‖U (reflectMovingPlane e m x)‖ ^ (P + 1)) volume :=
        (integrable_comp_reflectMovingPlane he m).mpr hUint
      refine setIntegral_mono_on hUint.integrableOn hUint_r.integrableOn measurableSet_ball
        fun x hx => ?_
      have hxlt : inner ℝ x e < m := by
        have h1 : inner ℝ x e ≤ ‖x‖ * ‖e‖ := real_inner_le_norm x e
        rw [he, mul_one] at h1
        have h2 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
        linarith
      rw [Real.norm_of_nonneg (hUpos x).le, Real.norm_of_nonneg (hUpos _).le]
      exact rpow_le_rpow (hUpos x).le (hm m le_rfl x hxlt).1 hP1.le
    rw [hcomp_int] at hle_ball
    exact (hM m hmM).not_ge hle_ball
  let m₀ := sSup Good
  have hrefl_cont (x : Space n) : Continuous (fun s : ℝ => reflectMovingPlane e s x) := by
    unfold reflectMovingPlane; fun_prop
  have hm₀_mem : m₀ ∈ Good := by
    intro m' hm' x hx
    rcases lt_or_eq_of_le hm' with hlt | rfl
    · obtain ⟨m₁, hm₁, hm₁_gt⟩ := exists_lt_of_lt_csSup hGood_nonempty hlt
      exact hm₁ m' hm₁_gt.le x hx
    · have hseq : ∀ k : ℕ, ∃ m₁ ∈ Good, m₀ - 1 / ((k : ℝ) + 1) < m₁ := fun k =>
        exists_lt_of_lt_csSup hGood_nonempty (sub_lt_self m₀ (by positivity))
      choose ms hms_mem hms_gt using hseq
      have hms_le : ∀ k, ms k ≤ m₀ := fun k => le_csSup hGood_bdd (hms_mem k)
      have hms_lim : Tendsto ms atTop (𝓝 m₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k => (hms_gt k).le) hms_le
        have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub hinv
      have hev : ∀ᶠ k in atTop, inner ℝ x e < ms k := hms_lim.eventually (Ioi_mem_nhds hx)
      have hlimU : Tendsto (fun k => U (reflectMovingPlane e (ms k) x)) atTop
          (𝓝 (U (reflectMovingPlane e m₀ x))) :=
        (hUc.comp (hrefl_cont x)).continuousAt.tendsto.comp hms_lim
      have hlimV : Tendsto (fun k => V (reflectMovingPlane e (ms k) x)) atTop
          (𝓝 (V (reflectMovingPlane e m₀ x))) :=
        (hVc.comp (hrefl_cont x)).continuousAt.tendsto.comp hms_lim
      exact ⟨ge_of_tendsto hlimU (hev.mono fun k hk => (hms_mem k (ms k) le_rfl x hk).1),
        ge_of_tendsto hlimV (hev.mono fun k hk => (hms_mem k (ms k) le_rfl x hk).2)⟩
  -- At `m₀`, strict comparison would push `Good` past `m₀`
  have hsym : ∀ x, U (reflectMovingPlane e m₀ x) = U x ∧ V (reflectMovingPlane e m₀ x) = V x := by
    rcases strong_dichotomy_unweighted he hl hP hQ hUc hVc hUpos hVpos hUi hVi hUeq hVeq
        (hm₀_mem m₀ le_rfl) with hsym | hstrict
    · exact hsym
    · exfalso
      have hbad_m₀ : Tendsto (fun s : ℝ => μ.real (bad0 e s U)) (𝓝 m₀) (𝓝 0) := by
        have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 m₀)
          (F := fun s => (bad0 e s U).indicator (1 : Space n → ℝ)) (f := fun _ => (0 : ℝ))
          (fun _ => 1)
          (.of_forall fun s => (measurable_one.indicator (measurableSet_bad0 hUc)).aestronglyMeasurable)
          (.of_forall fun s => .of_forall fun x => by by_cases hx : x ∈ bad0 e s U <;> simp [hx])
          (integrable_const _) ?_
        · simpa only [integral_indicator_one (measurableSet_bad0 hUc), integral_zero] using ht
        · refine hC.ac.ae_le ?_
          have hplane : ∀ᵐ x ∂volume, x ∉ movingPlane e m₀ := by
            rw [ae_iff]; simpa [movingPlane] using volume_movingPlane_eq_zero he m₀
          filter_upwards [hplane] with x hxp
          refine tendsto_const_nhds.congr' ?_
          rcases lt_or_gt_of_ne (show inner ℝ x e ≠ m₀ from hxp) with hxlt | hxgt
          · have hcont_s : ContinuousAt (fun s => U (reflectMovingPlane e s x)) m₀ :=
              (hUc.comp (hrefl_cont x)).continuousAt
            filter_upwards [hcont_s.eventually (Ioi_mem_nhds (hstrict x hxlt).1)] with s hs
            exact (indicator_of_notMem (fun hb => hs.not_ge hb.2.le) _).symm
          · filter_upwards [Iio_mem_nhds hxgt] with s hs
            exact (indicator_of_notMem (fun hb => hb.1.not_ge hs.le) _).symm
      obtain ⟨ε, hε, hball_ε⟩ := Metric.eventually_nhds_iff.mp (hbad_m₀.eventually (Iio_mem_nhds hδ))
      have hmem_push : m₀ + ε / 2 ∈ Good := by
        intro m' hm'
        rcases le_or_gt m' m₀ with hle | hgt
        · exact hm₀_mem m' hle
        · refine hsmall e he m' (hball_ε ?_)
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith
      have hle_sup := le_csSup hGood_bdd hmem_push
      linarith
  refine ⟨m₀, hsym, fun m hm => ?_⟩
  rcases strong_dichotomy_unweighted he hl hP hQ hUc hVc hUpos hVpos hUi hVi hUeq hVeq
      (hm₀_mem m hm.le) with hsym_m | hstrict_m
  · exfalso
    have hper : ∀ x, U (x + (2 * (m₀ - m)) • e) = U x := fun x => by
      rw [← reflectMovingPlane_comp_shift he m m₀ x, (hsym _).1, (hsym_m x).1]
    have hv0 := no_nonzero_period (by positivity : 0 < P + 1) hUc hUpos hUmem hper
    have hne : (2 * (m₀ - m)) • e ≠ 0 :=
      smul_ne_zero (by linarith) (norm_ne_zero_iff.mp (by rw [he]; norm_num))
    exact hne hv0
  · exact hstrict_m

private lemma coord_flip_neg {U : Space n → ℝ}
    (hcoord : ∀ i : Fin n, ∀ x : Space n,
      U (reflectMovingPlane (EuclideanSpace.single i 1) 0 x) = U x) :
    ∀ x : Space n, U (-x) = U x := by
  let flipTo (k : ℕ) (x : Space n) : Space n :=
    WithLp.toLp 2 (fun i : Fin n => if (i : ℕ) < k then -x i else x i)
  have hstep : ∀ k : ℕ, ∀ x : Space n, U (flipTo k x) = U x := by
    intro k
    induction k with
    | zero =>
      intro x
      have : flipTo 0 x = x := by ext i; simp [flipTo]
      rw [this]
    | succ k ih =>
      intro x
      by_cases hk : k < n
      · let i₀ : Fin n := ⟨k, hk⟩
        have heq : flipTo (k + 1) x =
            reflectMovingPlane (EuclideanSpace.single i₀ 1) 0 (flipTo k x) := by
          ext j
          simp only [reflectMovingPlane, flipTo, EuclideanSpace.inner_single_right, one_mul,
            sub_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have hsingle : (EuclideanSpace.single i₀ (1 : ℝ)).ofLp j = if j = i₀ then 1 else 0 := by
            exact PiLp.single_apply 2 ℝ i₀ (1 : ℝ) j
          rw [hsingle]
          have hi₀_lt : ¬ ((i₀ : ℕ) < k) := lt_irrefl k
          simp only [hi₀_lt, ite_false]
          by_cases hjk : j = i₀
          · subst hjk
            have h1 : (i₀ : ℕ) < k + 1 := Nat.lt_succ_self k
            simp [h1, hi₀_lt]; ring
          · have hneq : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
            have hiff : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by omega
            simp [hjk, hiff]
        rw [heq, hcoord i₀, ih]
      · have heq : flipTo (k + 1) x = flipTo k x := by
          ext j
          have h1 : (j : ℕ) < k := lt_of_lt_of_le j.2 (not_lt.mp hk)
          have h2 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt h1
          simp [flipTo, h1, h2]
        rw [heq, ih]
  intro x
  have hn : flipTo n x = -x := by ext i; simp [flipTo, i.2]
  rw [← hn]
  exact hstep n x

/-- Helper assembling `MovingPlanes.PhysicalFacts` from `Regular`, `Row`, `RadialStrict`,
and `ProfileFacts` (mirroring Track 04's private `physical_facts`). -/
private lemma physicalFacts_of_radial [NeZero n] {l β γ Q a p : ℝ} {U V : Space n → ℝ}
    (hU : MovingPlanes.Regular U) (hu : MovingPlanes.Row l β γ Q U V)
    (hr : MovingPlanes.RadialStrict U) (hr' : MovingPlanes.RadialStrict (MovingPlanes.X l γ Q V))
    (hp : ∀ e : Space n, ‖e‖ = 1 → MovingPlanes.ProfileFacts p (MovingPlanes.logRay a e U)) :
    MovingPlanes.PhysicalFacts a β p U (MovingPlanes.X l γ Q V) := by
  let e₀ : Space n := EuclideanSpace.single (⟨0, NeZero.pos n⟩ : Fin n) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨_, _, _, _, _, _, hd, _⟩ := hp e₀ he₀
  have hXpos : ∀ x : Space n, x ≠ 0 → 0 < MovingPlanes.X l γ Q V x := fun x hx => by
    have hux := hU.pos x hx
    rw [hu x hx] at hux
    exact pos_of_mul_pos_right hux (rpow_nonneg (norm_nonneg _) _)
  have hx : ContDiff ℝ 1 (MovingPlanes.logRay (a - β) e₀ (MovingPlanes.X l γ Q V)) := by
    rw [MovingPlanes.logRay_X he₀ hu] at hd; exact hd
  have unscale : ∀ {W : Space n → ℝ} {c : ℝ}, MovingPlanes.RadialStrict W →
      ContDiff ℝ 1 (MovingPlanes.logRay c e₀ W) → ContDiffOn ℝ 1 W {0}ᶜ := fun {W c} hWr hWd =>
    MovingPlanes.off_origin_C1 (a := c) hWd fun x hx => by
      have hpos := norm_pos_iff.mpr hx
      have hW : W (‖x‖ • e₀) = W x := hWr.1 (by simp [norm_smul, he₀])
      unfold MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
      rw [exp_log hpos, hW, mul_comm c, exp_mul, exp_log hpos, ← mul_assoc, ← rpow_add hpos,
        neg_add_cancel, rpow_zero, one_mul]
  refine ⟨hU, hr, hr', unscale hr hd, unscale hr' hx, fun e he => ?_⟩
  have hf := MovingPlanes.radial_fields he hXpos hr'
  exact ⟨hf.1, hf.2, MovingPlanes.logRay_X he hu a, hp e he⟩

/-- **Main Theorem 1A (Unweighted Moving-Plane Centering):**
For any critical exponents `E : Exponents n` with `E.β = 0, E.γ = 0` and any positive
finite-energy solution `E.solves z`, there exist a common translation center `x₀ : Space n`
and globally continuous, bounded, everywhere strictly positive, radially symmetric strictly
decreasing `C¹({0}ᶜ)` representatives `(U, V)` matching `x ↦ (z.1 (x + x₀), z.2 (x + x₀))` a.e.
and satisfying Track 04's `MovingPlanes.PhysicalFacts` and `MovingPlanes.ProfileFacts`. -/
theorem unweighted_solutions (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    {z : Pair n} (hz : E.solves z) :
    ∃ (x₀ : Space n) (U V : Space n → ℝ),
      (fun x => z.1 (x + x₀)) =ᵐ[volume] U ∧
      (fun x => z.2 (x + x₀)) =ᵐ[volume] V ∧
      Continuous U ∧ Continuous V ∧
      (∀ x, 0 < U x) ∧ (∀ x, 0 < V x) ∧
      MemLp U ∞ volume ∧ MemLp V ∞ volume ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * V y ^ E.Q)) ∧
      (∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * U y ^ E.P)) ∧
      (∀ x, U x = pot ((n : ℝ) - E.α) (fun y => V y ^ E.Q) x) ∧
      (∀ x, V x = pot ((n : ℝ) - E.α) (fun y => U y ^ E.P) x) ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U ∧
      MovingPlanes.PhysicalFacts E.a 0 E.P U (MovingPlanes.X ((n : ℝ) - E.α) 0 E.Q V) ∧
      MovingPlanes.PhysicalFacts E.b 0 E.Q V (MovingPlanes.X ((n : ℝ) - E.α) 0 E.P U) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hid := Riesz.steinWeiss E.admissible
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  obtain ⟨U, V, hUae, hVae, hUc, hVc, hUpos, hVpos, hU_top, hV_top, hUreg, hVreg,
    hUi, hVi, hUeq, hVeq, hUrow, hVrow⟩ := regular_of_solves_unweighted E hβ hγ hz
  have hUmem : MemLp U (ENNReal.ofReal (E.P + 1)) volume := hz.2.1.ae_eq hUae
  have hVmem : MemLp V (ENNReal.ofReal (E.Q + 1)) volume := hz.2.2.1.ae_eq hVae
  have : IsFiniteMeasure (MovingPlanes.energyMeasure U (E.P + 1)) :=
    finite_energyMeasure_of_memLp (by positivity) hUmem
  have : IsFiniteMeasure (MovingPlanes.energyMeasure V (E.Q + 1)) :=
    finite_energyMeasure_of_memLp (by positivity) hVmem
  have hUrow' : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U V := by rwa [hβ, hγ]
  have hVrow' : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V U := by rwa [hβ, hγ]
  -- Directional symmetry plane for EVERY unit vector `e`
  have hdir : ∀ e : Space n, ‖e‖ = 1 →
      ∃ m₀ : ℝ,
        (∀ x, U (reflectMovingPlane e m₀ x) = U x ∧ V (reflectMovingPlane e m₀ x) = V x) ∧
        (∀ m < m₀, ∀ x, inner ℝ x e < m →
          U x < U (reflectMovingPlane e m x) ∧ V x < V (reflectMovingPlane e m x)) := by
    intro e he
    rcases MovingPlanes.restriction_or_swap E hUreg hVreg hUrow' hVrow' hUmem hVmem with hC | hC
    · rw [hβ, hγ] at hC
      exact unweighted_plane_symmetry_of_gain hl hP0 hQ0 hUc hVc hUpos hVpos hUmem
        hUi hVi hUeq hVeq hC he
    · rw [hβ, hγ] at hC
      obtain ⟨m₀, hsym, hstr⟩ := unweighted_plane_symmetry_of_gain hl hQ0 hP0 hVc hUc hVpos hUpos
        hVmem hVi hUi hVeq hUeq hC he
      exact ⟨m₀, fun x => (hsym x).symm, fun m hm x hx => (hstr m hm x hx).symm⟩
  -- Define common center `x₀` from coordinate symmetry planes
  have hbasis_norm (i : Fin n) : ‖(EuclideanSpace.single i (1 : ℝ) : Space n)‖ = 1 := by simp
  let mCoord (i : Fin n) : ℝ := (hdir (EuclideanSpace.single i 1) (hbasis_norm i)).choose
  have hmCoord_sym (i : Fin n) :=
    (hdir (EuclideanSpace.single i 1) (hbasis_norm i)).choose_spec.1
  let x₀ : Space n := WithLp.toLp 2 mCoord
  let U₀ (x : Space n) : ℝ := U (x + x₀)
  let V₀ (x : Space n) : ℝ := V (x + x₀)
  have hmp_shift : MeasurePreserving (fun x : Space n => x + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  have hU₀ae : (fun x => z.1 (x + x₀)) =ᵐ[volume] U₀ :=
    hmp_shift.quasiMeasurePreserving.ae_eq_comp hUae
  have hV₀ae : (fun x => z.2 (x + x₀)) =ᵐ[volume] V₀ :=
    hmp_shift.quasiMeasurePreserving.ae_eq_comp hVae
  have hU₀c : Continuous U₀ := hUc.comp (continuous_id.add continuous_const)
  have hV₀c : Continuous V₀ := hVc.comp (continuous_id.add continuous_const)
  have hU₀pos : ∀ x, 0 < U₀ x := fun x => hUpos (x + x₀)
  have hV₀pos : ∀ x, 0 < V₀ x := fun x => hVpos (x + x₀)
  have hU₀_top : MemLp U₀ ∞ volume := hU_top.comp_measurePreserving hmp_shift
  have hV₀_top : MemLp V₀ ∞ volume := hV_top.comp_measurePreserving hmp_shift
  have hU₀mem : MemLp U₀ (ENNReal.ofReal (E.P + 1)) volume := hUmem.comp_measurePreserving hmp_shift
  have hV₀mem : MemLp V₀ (ENNReal.ofReal (E.Q + 1)) volume := hVmem.comp_measurePreserving hmp_shift
  have hU₀reg : MovingPlanes.Regular U₀ := ⟨fun x _ => hU₀pos x, hU₀c.measurable, fun x _ => hU₀c.continuousAt⟩
  have hV₀reg : MovingPlanes.Regular V₀ := ⟨fun x _ => hV₀pos x, hV₀c.measurable, fun x _ => hV₀c.continuousAt⟩
  have hU₀i : ∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * V₀ y ^ E.Q) := fun x => by
    have h := (hUi (x + x₀)).comp_add_right x₀
    refine h.congr (.of_forall fun y => ?_)
    dsimp only [riesz, V₀]; rw [add_sub_add_right_eq_sub]
  have hV₀i : ∀ x, Integrable (fun y => riesz ((n : ℝ) - E.α) x y * U₀ y ^ E.P) := fun x => by
    have h := (hVi (x + x₀)).comp_add_right x₀
    refine h.congr (.of_forall fun y => ?_)
    dsimp only [riesz, U₀]; rw [add_sub_add_right_eq_sub]
  have hU₀eq : ∀ x, U₀ x = pot ((n : ℝ) - E.α) (fun y => V₀ y ^ E.Q) x := fun x => by
    dsimp only [U₀]; rw [hUeq (x + x₀)]; unfold pot
    rw [← integral_add_right_eq_self (fun y => riesz ((n : ℝ) - E.α) (x + x₀) y * V y ^ E.Q) x₀]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [riesz, V₀]; rw [add_sub_add_right_eq_sub]
  have hV₀eq : ∀ x, V₀ x = pot ((n : ℝ) - E.α) (fun y => U₀ y ^ E.P) x := fun x => by
    dsimp only [V₀]; rw [hVeq (x + x₀)]; unfold pot
    rw [← integral_add_right_eq_self (fun y => riesz ((n : ℝ) - E.α) (x + x₀) y * U y ^ E.P) x₀]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [riesz, U₀]; rw [add_sub_add_right_eq_sub]
  have hU₀row : MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U₀ V₀ := fun x _ => by
    rw [neg_zero, rpow_zero, one_mul, X0_eq hU₀eq]
  have hV₀row : MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V₀ U₀ := fun x _ => by
    rw [neg_zero, rpow_zero, one_mul, X0_eq hV₀eq]
  -- Coordinate hyperplane symmetries give central inversion `U₀(-x) = U₀(x)`
  have hU₀_even : ∀ x, U₀ (-x) = U₀ x := by
    refine coord_flip_neg fun i x => ?_
    dsimp only [U₀]
    have hinner : inner ℝ x₀ (EuclideanSpace.single i (1 : ℝ)) = mCoord i := by
      simp [x₀, EuclideanSpace.inner_single_right]
    have hsh := reflectMovingPlane_add_right (e := EuclideanSpace.single i 1) (mCoord i) x x₀
    rw [hinner, sub_self] at hsh
    rw [← hsh]
    exact (hmCoord_sym i (x + x₀)).1
  -- For every unit `e`, the shifted symmetry plane `m'` satisfies `m' = 0`
  have hstrict0 : ∀ e : Space n, ‖e‖ = 1 → ∀ m < 0,
      MovingPlanes.Strict e m U₀ ∧ MovingPlanes.Strict e m V₀ := by
    intro e he m hm
    obtain ⟨m₀, hsym_e, hstr_e⟩ := hdir e he
    let m' : ℝ := m₀ - inner ℝ x₀ e
    have hsym_m' : ∀ x, U₀ (reflectMovingPlane e m' x) = U₀ x := fun x => by
      dsimp only [U₀, m']
      rw [← reflectMovingPlane_add_right m₀ x x₀]
      exact (hsym_e (x + x₀)).1
    have hsym_neg_m' : ∀ x, U₀ (reflectMovingPlane e (-m') x) = U₀ x := fun x => by
      rw [← reflectMovingPlane_neg_arg m' x, hU₀_even, hsym_m', hU₀_even]
    have hm'0 : m' = 0 := by
      have hper : ∀ x, U₀ (x + (2 * (m' - (-m'))) • e) = U₀ x := fun x => by
        rw [← reflectMovingPlane_comp_shift he (-m') m' x, hsym_m', hsym_neg_m']
      have hv0 := no_nonzero_period (by positivity : 0 < E.P + 1) hU₀c hU₀pos hU₀mem hper
      have hene : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
      have hsc := (smul_eq_zero.mp hv0).resolve_right hene
      linarith
    have hm_lt : m + inner ℝ x₀ e < m₀ := by dsimp only [m'] at hm'0; linarith
    constructor <;> intro x hx
    · have hx' : inner ℝ (x + x₀) e < m + inner ℝ x₀ e := by rw [inner_add_left]; linarith [hx.1]
      have hsh := reflectMovingPlane_add_right (e := e) (m + inner ℝ x₀ e) x x₀
      rw [add_sub_cancel_right] at hsh
      dsimp only [U₀]; rw [← hsh]
      exact (hstr_e (m + inner ℝ x₀ e) hm_lt (x + x₀) hx').1
    · have hx' : inner ℝ (x + x₀) e < m + inner ℝ x₀ e := by rw [inner_add_left]; linarith [hx.1]
      have hsh := reflectMovingPlane_add_right (e := e) (m + inner ℝ x₀ e) x x₀
      rw [add_sub_cancel_right] at hsh
      dsimp only [V₀]; rw [← hsh]
      exact (hstr_e (m + inner ℝ x₀ e) hm_lt (x + x₀) hx').2
  have hU₀rad : MovingPlanes.RadialStrict U₀ :=
    MovingPlanes.strict_off_origin hn hU₀reg.pos hU₀reg.cont (fun e he m hm => (hstrict0 e he m hm).1)
  have hV₀rad : MovingPlanes.RadialStrict V₀ :=
    MovingPlanes.strict_off_origin hn hV₀reg.pos hV₀reg.cont (fun e he m hm => (hstrict0 e he m hm).2)
  have hXeqU : MovingPlanes.X ((n : ℝ) - E.α) 0 E.Q V₀ = U₀ := funext (X0_eq hU₀eq)
  have hXeqV : MovingPlanes.X ((n : ℝ) - E.α) 0 E.P U₀ = V₀ := funext (X0_eq hV₀eq)
  have hU₀rowE : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U₀ V₀ := by rwa [hβ, hγ]
  have hV₀rowE : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V₀ U₀ := by rwa [hβ, hγ]
  have hprofs : ∀ e : Space n, ‖e‖ = 1 →
      MovingPlanes.ProfileFacts E.P (MovingPlanes.logRay E.a e U₀) ∧
      MovingPlanes.ProfileFacts E.Q (MovingPlanes.logRay E.b e V₀) := fun e he =>
    MovingPlanes.profiles_of_radial E he hU₀reg hV₀reg hU₀rowE hV₀rowE hU₀rad hV₀rad hU₀mem hV₀mem
  refine ⟨x₀, U₀, V₀, hU₀ae, hV₀ae, hU₀c, hV₀c, hU₀pos, hV₀pos, hU₀_top, hV₀_top,
    hU₀i, hV₀i, hU₀eq, hV₀eq, hU₀row, hV₀row,
    physicalFacts_of_radial hU₀reg hU₀row hU₀rad (hXeqU.symm ▸ hU₀rad) (fun e he => (hprofs e he).1),
    physicalFacts_of_radial hV₀reg hV₀row hV₀rad (hXeqV.symm ▸ hV₀rad) (fun e he => (hprofs e he).2)⟩

/-- Direct Phase-2C-compatible centering interface matching `UnconditionalPath.lean`'s
`UnweightedCentering E` signature. -/
theorem unweighted_centering (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    {z : Pair n} (hz : E.solves z) :
    ∃ (x₀ : Space n) (U V : Space n → ℝ),
      (fun x => z.1 (x + x₀)) =ᵐ[volume] U ∧
      (fun x => z.2 (x + x₀)) =ᵐ[volume] V ∧
      MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U ∧
      MovingPlanes.RadialStrict U ∧ MovingPlanes.RadialStrict V := by
  obtain ⟨x₀, U, V, hUa, hVa, _, _, _, _, _, _, _, _, _, _, hUr, hVr, hUp, hVp⟩ :=
    unweighted_solutions E hβ hγ hz
  exact ⟨x₀, U, V, hUa, hVa, hUp.1, hVp.1, hUr, hVr, hUp.2.1, hVp.2.1⟩

/-- Every `Exponents.extremal f` (weighted or unweighted) rescales to a positive finite-energy
solution `E.solves (U, V)` with common energy `E_val = (E.pairing f)^{-n / (α - β - γ)}`,
discharging all 5 hypotheses of `MorseCompactness.extremal_to_solves` unconditionally from
`HLSBound`. -/
theorem extremal_solves (E : Exponents n) {f : Pair n} (hf : E.extremal f) :
    let C := E.pairing f
    let E_val := C ^ (-(n : ℝ) / (E.α - E.β - E.γ))
    let U : Space n → ℝ := fun x => E_val ^ (1 / (E.P + 1)) * f.1 x ^ (E.p - 1)
    let V : Space n → ℝ := fun y => E_val ^ (1 / (E.Q + 1)) * f.2 y ^ (E.r - 1)
    0 < C ∧ E.solves (U, V) ∧ (∫ x, U x ^ (E.P + 1)) = E_val ∧ (∫ y, V y ^ (E.Q + 1)) = E_val := by
  have hid := Riesz.steinWeiss E.admissible
  have hp0 : 0 < E.p := zero_lt_one.trans hid.p_gt
  have hr0 : 0 < E.r := zero_lt_one.trans hid.r_gt
  have hfin : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hcrit_dim : Riesz.Critical (Module.finrank ℝ (Space n)) E.α E.β E.γ E.p E.r := by
    simpa only [hfin] using E.admissible
  have hpot_eq : ∀ (β γ : ℝ) (g : Space n → ℝ),
      SteinWeiss.weighted (volume : Measure (Space n)) E.α β γ g = E.potential β γ g := fun β γ g => by
    funext x; unfold SteinWeiss.weighted Exponents.potential riesz
    simp only [hfin, neg_sub]
  have hC_pos : 0 < E.pairing f := by
    have hsharp_pos : 0 < E.sharp.toReal :=
      ENNReal.toReal_pos E.sharp_pos.ne' E.sharp_lt_top.ne
    let S : Set ℝ := {a | ∃ z : Pair n, E.unitPair z ∧ a = |E.pairing z|}
    have hS_ne : S.Nonempty := ⟨|E.pairing f|, f, hf.1, rfl⟩
    rw [E.sharp_toReal] at hsharp_pos
    obtain ⟨a, ⟨z, hz_u, rfl⟩, ha_pos⟩ := exists_lt_of_lt_csSup hS_ne hsharp_pos
    have hf_nn : 0 ≤ E.pairing f := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hf.2.1] with x hx
      refine mul_nonneg hx.1 (mul_nonneg (rpow_nonneg (norm_nonneg _) _) ?_)
      refine integral_nonneg_of_ae (hf.2.1.mono fun y hy => ?_)
      exact mul_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _)) hy.2
    have hle := hf.2.2 z hz_u
    rw [abs_of_nonneg hf_nn] at hle
    exact ha_pos.trans_le hle
  have hS_mem : MemLp (E.potential E.β E.γ f.2) (ENNReal.ofReal (E.P + 1)) volume :=
    (E.steinWeiss.choose_spec.2 hf.1.2.1).2.1
  have hSt_mem : MemLp (E.potential E.γ E.β f.1) (ENNReal.ofReal (E.Q + 1)) volume :=
    (E.steinWeiss_swap.choose_spec.2 hf.1.1).2.1
  have hsupp_pos : ∀ {g : Space n → ℝ} {q : ℝ}, 0 < q → (∫ x, |g x| ^ q) = 1 →
      0 < volume (Function.support g) := by
    intro g q hq h1
    by_contra h0
    have hzero : g =ᵐ[volume] 0 := by
      rw [EventuallyEq, ae_iff]
      exact le_antisymm (le_of_not_gt h0) bot_le
    have : (∫ x, |g x| ^ q) = 0 :=
      integral_eq_zero_of_ae (hzero.mono fun x hx => by simp [hx, zero_rpow hq.ne'])
    linarith
  have hS_pos : ∀ᵐ x, 0 < E.potential E.β E.γ f.2 x :=
    E.potential_pos hf.1.2.1 (hf.2.1.mono fun _ h => h.2) (hsupp_pos hr0 hf.1.2.2.2)
  have hSt_pos : ∀ᵐ y, 0 < E.potential E.γ E.β f.1 y := by
    let E' : Exponents n := ⟨E.α, E.γ, E.β, E.r, E.p, E.admissible.swap⟩
    exact E'.potential_pos hf.1.1 (hf.2.1.mono fun _ h => h.1) (hsupp_pos hp0 hf.1.2.2.1)
  have hadj : ∀ g : Space n → ℝ, MemLp g (ENNReal.ofReal E.r) volume →
      (∫ x, f.1 x * E.potential E.β E.γ g x) = ∫ y, g y * E.potential E.γ E.β f.1 y := fun g hg => by
    have h := SteinWeiss.adjoint hcrit_dim hf.1.1 hg
    rwa [hpot_eq, hpot_eq] at h
  exact ⟨hC_pos, MorseCompactness.extremal_to_solves E hf hC_pos hS_mem hSt_mem hS_pos hSt_pos hadj⟩

/-- **Main Theorem 1B (Unweighted Extremal Centering):**
Every nonnegative extremal `E.extremal f` of unweighted critical HLS (`E.β = E.γ = 0`) rescales
to a solution whose translate by a common center `x₀ : Space n` coincides a.e. with radial,
strictly decreasing, globally continuous and bounded `C¹({0}ᶜ)` representatives `(U, V)`
satisfying Track 04's `PhysicalFacts` and `ProfileFacts`. -/
theorem unweighted_extremal_centering (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    {f : Pair n} (hf : E.extremal f) :
    let C := E.pairing f
    let E_val := C ^ (-(n : ℝ) / (E.α - E.β - E.γ))
    ∃ (x₀ : Space n) (U V : Space n → ℝ),
      (fun x => E_val ^ (1 / (E.P + 1)) * f.1 (x + x₀) ^ (E.p - 1)) =ᵐ[volume] U ∧
      (fun x => E_val ^ (1 / (E.Q + 1)) * f.2 (x + x₀) ^ (E.r - 1)) =ᵐ[volume] V ∧
      (∫ x, U x ^ (E.P + 1)) = E_val ∧
      (∫ y, V y ^ (E.Q + 1)) = E_val ∧
      Continuous U ∧ Continuous V ∧
      (∀ x, 0 < U x) ∧ (∀ x, 0 < V x) ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U ∧
      MovingPlanes.PhysicalFacts E.a 0 E.P U (MovingPlanes.X ((n : ℝ) - E.α) 0 E.Q V) ∧
      MovingPlanes.PhysicalFacts E.b 0 E.Q V (MovingPlanes.X ((n : ℝ) - E.α) 0 E.P U) := by
  intro C E_val
  obtain ⟨_, hsol, hEU, hEV⟩ := extremal_solves E hf
  obtain ⟨x₀, U, V, hUae, hVae, hUc, hVc, hUpos, hVpos, _, _, _, _, _, _, hUr, hVr, hUp, hVp⟩ :=
    unweighted_solutions E hβ hγ hsol
  have hEU' : (∫ x, U x ^ (E.P + 1)) = E_val := by
    have h1 : (∫ x, U x ^ (E.P + 1)) =
        ∫ x, (E_val ^ (1 / (E.P + 1)) * f.1 (x + x₀) ^ (E.p - 1)) ^ (E.P + 1) :=
      integral_congr_ae (hUae.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [h1, integral_add_right_eq_self
      (fun x => (E_val ^ (1 / (E.P + 1)) * f.1 x ^ (E.p - 1)) ^ (E.P + 1)) x₀]
    exact hEU
  have hEV' : (∫ y, V y ^ (E.Q + 1)) = E_val := by
    have h1 : (∫ y, V y ^ (E.Q + 1)) =
        ∫ y, (E_val ^ (1 / (E.Q + 1)) * f.2 (y + x₀) ^ (E.r - 1)) ^ (E.Q + 1) :=
      integral_congr_ae (hVae.symm.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
    rw [h1, integral_add_right_eq_self
      (fun y => (E_val ^ (1 / (E.Q + 1)) * f.2 y ^ (E.r - 1)) ^ (E.Q + 1)) x₀]
    exact hEV
  exact ⟨x₀, U, V, hUae, hVae, hEU', hEV', hUc, hVc, hUpos, hVpos, hUr, hVr, hUp, hVp⟩

end UnweightedMovingPlanes

/-! ## Section 3: Concrete Full-Space, Radial, and Cylindrical Operators & `Global.RadialSector` -/

section ConcreteRadialSector

open scoped InnerProduct Pointwise

variable {n : ℕ}

/-- `LinearIsometry` version of `Lp.compMeasurePreserving` on `L²`. -/
private def lpCompLI {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (f : α → β) (hf : MeasurePreserving f μ ν) :
    Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := Lp.compMeasurePreserving f hf
  map_add' g₁ g₂ := map_add (Lp.compMeasurePreserving f hf) g₁ g₂
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (Lp.compMeasurePreserving f hf g),
      Lp.coeFn_compMeasurePreserving g hf] with x hx1 hx2 hx3 hx4
    change (Lp.compMeasurePreserving f hf (c • g)) x = (c • Lp.compMeasurePreserving f hf g) x
    have hx1' : (Lp.compMeasurePreserving f hf (c • g)) x = (c • g) (f x) := hx1
    have hx2' : (c • g) (f x) = c * g (f x) := hx2
    have hx3' : (c • Lp.compMeasurePreserving f hf g) x = c * (Lp.compMeasurePreserving f hf g) x := hx3
    have hx4' : (Lp.compMeasurePreserving f hf g) x = g (f x) := hx4
    rw [hx1', hx2', hx3', hx4']
  norm_map' g := by
    change ‖Lp.compMeasurePreserving f hf g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving g hf),
      eLpNorm_comp_measurePreserving (Lp.memLp g).1 hf]

/-- Measurable real-valued `limsup` built from `ℝ≥0∞` `limsup` of positive and negative parts. -/
private def limsupReal {α : Type*} (f : ℕ → α → ℝ) (x : α) : ℝ :=
  (Filter.limsup (fun j => ENNReal.ofReal (f j x)) atTop).toReal -
    (Filter.limsup (fun j => ENNReal.ofReal (-f j x)) atTop).toReal

private lemma measurable_limsupReal {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ j, Measurable (f j)) :
    Measurable (limsupReal f) := by
  unfold limsupReal
  exact (ENNReal.measurable_toReal.comp (Measurable.limsup fun j => (hf j).ennreal_ofReal)).sub
    (ENNReal.measurable_toReal.comp (Measurable.limsup fun j => (hf j).neg.ennreal_ofReal))

private lemma limsupReal_eq_of_tendsto {α : Type*} {f : ℕ → α → ℝ} {x : α} {c : ℝ}
    (h : Tendsto (fun j => f j x) atTop (𝓝 c)) :
    limsupReal f x = c := by
  have h1 : Tendsto (fun j => ENNReal.ofReal (f j x)) atTop (𝓝 (ENNReal.ofReal c)) :=
    (ENNReal.continuous_ofReal.tendsto c).comp h
  have h2 : Tendsto (fun j => ENNReal.ofReal (-f j x)) atTop (𝓝 (ENNReal.ofReal (-c))) :=
    (ENNReal.continuous_ofReal.tendsto (-c)).comp h.neg
  unfold limsupReal
  rw [h1.limsup_eq, h2.limsup_eq]
  rcases le_total 0 c with hc | hc
  · rw [ENNReal.toReal_ofReal hc, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc),
      ENNReal.toReal_zero, sub_zero]
  · rw [ENNReal.ofReal_of_nonpos hc, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr hc), zero_sub, neg_neg]

/-- Swap `(β, γ, p, r)` in `Global.Exponents n`. -/
def swapExp (E : Exponents n) : Exponents n :=
  ⟨E.α, E.γ, E.β, E.r, E.p, E.admissible.swap⟩

/-- Adjoint integral representation of `Compactness.schurOp` via Tonelli-Fubini. -/
theorem schurOp_adjoint_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    let hKs : AEStronglyMeasurable (Function.uncurry (Function.swap K)) (ν.prod μ) :=
      hK.comp_measurePreserving Measure.measurePreserving_swap
    (Compactness.schurOp hK hA_top hB_top hA hB)† =
      Compactness.schurOp hKs hB_top hA_top hB hA := by
  intro hKs
  let T := Compactness.schurOp hK hA_top hB_top hA hB
  let T' := Compactness.schurOp hKs hB_top hA_top hB hA
  ext f : 1
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪f, T g⟫_ℝ = ⟪T' f, g⟫_ℝ
  rw [L2.inner_def, L2.inner_def]
  have hTg := Compactness.schurOp_representsGen hK hA_top hB_top hA hB g
  have hTf := Compactness.schurOp_representsGen hKs hB_top hA_top hB hA f
  have hL : (∫ x, ⟪f x, T g x⟫_ℝ ∂μ) = ∫ x, ∫ y, f x * (K x y * g y) ∂ν ∂μ := by
    refine integral_congr_ae (hTg.mono fun x hx => ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hx.2, mul_comm _ (f x), ← integral_const_mul]
  have hR : (∫ y, ⟪T' f y, g y⟫_ℝ ∂ν) = ∫ y, ∫ x, f x * (K x y * g y) ∂μ ∂ν := by
    refine integral_congr_ae (hTf.mono fun y hy => ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hy.2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [Function.swap]; ring
  rw [hL, hR]
  have hprod_meas : AEStronglyMeasurable
      (fun p : α × β => f p.1 * (K p.1 p.2 * g p.2)) (μ.prod ν) :=
    ((Lp.memLp f).1.comp_fst).mul (hK.mul ((Lp.memLp g).1.comp_snd))
  have hprod_int : Integrable (fun p : α × β => f p.1 * (K p.1 p.2 * g p.2)) (μ.prod ν) := by
    refine ⟨hprod_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hprod_meas.aemeasurable.enorm]
    have hinner : ∀ x, (∫⁻ y, ‖f x * (K x y * g y)‖ₑ ∂ν) =
        ‖f x‖ₑ * ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ∂ν := fun x => by
      simp_rw [enorm_mul]
      exact lintegral_const_mul' _ _ enorm_ne_top
    simp_rw [hinner]
    have hS_meas : AEMeasurable (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ∂ν) μ :=
      (Scout4.Kernel.aestronglyMeasurable_lintegral_mul hK.aemeasurable.enorm
        (Lp.memLp g).1.aemeasurable.enorm).aemeasurable
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
      (Lp.memLp f).1.aemeasurable.enorm hS_meas
    have hS_bd := Scout4.Kernel.eLpNorm_lintegral_mul_le_of_schur (p := 2) (by norm_num)
      (K := fun x y => ‖K x y‖ₑ) hK.aemeasurable.enorm (Lp.memLp g).1.aemeasurable.enorm hA hB
    have hfin_f : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < ∞ := by
      have h2 := (Lp.memLp f).eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        ENNReal.toReal_ofNat] at h2
    have hfin_S : (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ∂ν) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < ∞ := by
      have h2 : eLpNorm (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖g y‖ₑ ∂ν) 2 μ < ∞ := by
        refine hS_bd.trans_lt ?_
        rw [eLpNorm_enorm g]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hA_top)
            (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_top))
          (Lp.memLp g).eLpNorm_lt_top
      rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        ENNReal.toReal_ofNat] at h2
    exact hHolder.trans_lt (ENNReal.mul_lt_top hfin_f hfin_S)
  exact integral_integral_swap hprod_int

theorem schurOp_adjoint_representsGen {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {K : α → β → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    {A B : ℝ≥0∞} (hA_top : A ≠ ∞) (hB_top : B ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A)
    (hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B) :
    Compactness.RepresentsGen ((Compactness.schurOp hK hA_top hB_top hA hB)†) (Function.swap K) := by
  rw [schurOp_adjoint_eq hK hA_top hB_top hA hB]
  exact Compactness.schurOp_representsGen _ hB_top hA_top hB hA

/-- Reflection `σ e` preserves the unit sphere surface measure `SecantSpectrum.surface n`. -/
private lemma measurePreserving_reflect_surface (e : Space n) :
    MeasurePreserving (fun θ : SecantSpectrum.Directions n =>
      (⟨σ e (θ : Space n), by simp⟩ : SecantSpectrum.Directions n))
      (SecantSpectrum.surface n) (SecantSpectrum.surface n) := by
  let R : SecantSpectrum.Directions n → SecantSpectrum.Directions n :=
    fun θ => ⟨σ e (θ : Space n), by simp⟩
  have hm : Measurable R := ((σ e).continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, SecantSpectrum.surface,
    Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have heq : (Ioo (0 : ℝ) 1) • (Subtype.val '' (R ⁻¹' s)) =
      (σ e) ⁻¹' ((Ioo (0 : ℝ) 1) • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, _, ⟨R θ, hθ, rfl⟩, ?_⟩
      change r • σ e (θ : Space n) = σ e (r • (θ : Space n))
      rw [map_smul]
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, hx⟩
      have hθ' : R θ ∈ R ⁻¹' s := by
        change R (R θ) ∈ s
        have : R (R θ) = θ := Subtype.ext (reflect_twice e (θ : Space n))
        rwa [this]
      refine ⟨r, hr, _, ⟨R θ, hθ', rfl⟩, ?_⟩
      change r • σ e (θ : Space n) = x
      have hx' : σ e (r • (θ : Space n)) = σ e (σ e x) := congrArg (σ e) hx
      rw [map_smul, reflect_twice] at hx'
      exact hx'
  rw [heq]
  have hmp : MeasurePreserving (σ e) (volume : Measure (Space n)) volume :=
    (σ e).measurePreserving
  exact hmp.measure_preimage_emb (σ e).toHomeomorph.measurableEmbedding _

/-- Polar coordinate `lintegral` on `Space n`. -/
private lemma lintegral_polar [NeZero n] {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Space n, F x) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ∫⁻ θ : SecantSpectrum.Directions n, F (r • (θ : Space n)) ∂SecantSpectrum.surface n := by
  let μ : Measure (Space n) := volume
  let σ : Measure (SecantSpectrum.Directions n) := SecantSpectrum.surface n
  let ν : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow (n - 1)
  have hfin : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hfin] at hmp
  let g : SecantSpectrum.Directions n × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => F ((p.2 : ℝ) • (p.1 : Space n))
  have hg_meas : Measurable g :=
    hF.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  have hcomp : g ∘ homeomorphUnitSphereProd (Space n) =
      fun x : ({(0 : Space n)}ᶜ : Set (Space n)) => F (x : Space n) := by
    funext x
    have hx : (x : Space n) ≠ 0 := x.2
    simp [g, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h1 : (∫⁻ x : Space n, F x) =
      ∫⁻ x : ({(0 : Space n)}ᶜ : Set (Space n)), F (x : Space n) ∂(μ.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [h1, ← hcomp]
  change (∫⁻ x, g (homeomorphUnitSphereProd (Space n) x) ∂(μ.comap Subtype.val)) = _
  rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) g]
  change (∫⁻ p, g p ∂(σ.prod ν)) = _
  rw [lintegral_prod_symm g hg_meas.aemeasurable]
  simp only [ν, Measure.volumeIoiPow]
  rw [lintegral_withDensity_eq_lintegral_mul _
    ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal)
    (hg_meas.lintegral_prod_left')]
  exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) *
      ∫⁻ θ : SecantSpectrum.Directions n, F (r • (θ : Space n)) ∂σ)

/-- Polar coordinate Bochner `integral` on `Space n`. -/
private lemma integral_polar [NeZero n] {F : Space n → ℝ} (hF : Integrable F volume) :
    (∫ x : Space n, F x) =
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        ∫ θ : SecantSpectrum.Directions n, F (r • (θ : Space n)) ∂SecantSpectrum.surface n := by
  let μ : Measure (Space n) := volume
  let σ : Measure (SecantSpectrum.Directions n) := SecantSpectrum.surface n
  let ν : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow (n - 1)
  have hfin : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hfin] at hmp
  let g : SecantSpectrum.Directions n × Ioi (0 : ℝ) → ℝ :=
    fun p => F ((p.2 : ℝ) • (p.1 : Space n))
  have hcomp : g ∘ homeomorphUnitSphereProd (Space n) =
      fun x : ({(0 : Space n)}ᶜ : Set (Space n)) => F (x : Space n) := by
    funext x
    have hx : (x : Space n) ≠ 0 := x.2
    simp [g, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hFsub : Integrable (fun x : ({(0 : Space n)}ᶜ : Set (Space n)) => F (x : Space n))
      (μ.comap Subtype.val) :=
    ((measurePreserving_subtype_coe (measurableSet_singleton _).compl).integrable_comp_emb
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl)).mpr hF.integrableOn
  have hg_int : Integrable g (σ.prod ν) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    rwa [hcomp]
  have h1 : (∫ x : Space n, F x) =
      ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), F (x : Space n) ∂(μ.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [h1, ← hcomp]
  change (∫ x, g (homeomorphUnitSphereProd (Space n) x) ∂(μ.comap Subtype.val)) = _
  rw [hmp.integral_comp (Homeomorph.measurableEmbedding _) g]
  change (∫ p, g p ∂(σ.prod ν)) = _
  rw [integral_prod_symm g hg_int]
  simp only [ν, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h2 : (fun r : Ioi (0 : ℝ) => (ENNReal.ofReal ((r : ℝ) ^ (n - 1))).toReal •
      ∫ θ : SecantSpectrum.Directions n, F ((r : ℝ) • (θ : Space n)) ∂σ) =
      fun r : Ioi (0 : ℝ) => (r : ℝ) ^ (n - 1) *
      ∫ θ : SecantSpectrum.Directions n, F ((r : ℝ) • (θ : Space n)) ∂σ := by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.le _), smul_eq_mul]
  rw [h2]
  exact integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
    (fun r : ℝ => r ^ (n - 1) *
      ∫ θ : SecantSpectrum.Directions n, F (r • (θ : Space n)) ∂σ)

/-- Spherical average of `riesz l x (s • θ)` depends only on `‖x‖` and equals `(haarKernel e l).K ‖x‖ s`. -/
private lemma spherical_riesz_eq_haar {e : Space n} (he : ‖e‖ = 1) (l : ℝ)
    (x : Space n) (s : ℝ) :
    (∫ θ : SecantSpectrum.Directions n, riesz l x (s • (θ : Space n))
      ∂SecantSpectrum.surface n) =
      (SecantSpectrum.haarKernel e l).K ‖x‖ s := by
  by_cases hx : x = 0
  · subst hx
    change (∫ θ : SecantSpectrum.Directions n, riesz l 0 (s • (θ : Space n))
        ∂SecantSpectrum.surface n) =
      ∫ θ : SecantSpectrum.Directions n, riesz l (‖(0 : Space n)‖ • e) (s • (θ : Space n))
        ∂SecantSpectrum.surface n
    simp only [norm_zero, zero_smul]
  · let u : Space n := ‖x‖ • e
    have hnorm : ‖x‖ = ‖u‖ := by simp [u, norm_smul, he]
    by_cases hxu : x = u
    · change (∫ θ : SecantSpectrum.Directions n, riesz l x (s • (θ : Space n))
          ∂SecantSpectrum.surface n) =
        ∫ θ : SecantSpectrum.Directions n, riesz l (‖x‖ • e) (s • (θ : Space n))
          ∂SecantSpectrum.surface n
      conv_lhs => rw [hxu]
    · let d : Space n := x - u
      have hσx : σ d x = u := Submodule.reflection_sub hnorm
      let R : SecantSpectrum.Directions n → SecantSpectrum.Directions n :=
        fun θ => ⟨σ d (θ : Space n), by simp⟩
      have hmp := measurePreserving_reflect_surface d
      have hemb : MeasurableEmbedding R := by
        refine hmp.measurable.measurableEmbedding (fun θ₁ θ₂ h => Subtype.ext ?_)
        have := congrArg (fun θ : SecantSpectrum.Directions n => σ d (θ : Space n)) h
        simpa [R, reflect_twice] using this
      have hcomp := hmp.integral_comp hemb
        (fun θ : SecantSpectrum.Directions n => riesz l u (s • (θ : Space n)))
      change (∫ θ : SecantSpectrum.Directions n, riesz l x (s • (θ : Space n))
          ∂SecantSpectrum.surface n) =
        ∫ θ : SecantSpectrum.Directions n, riesz l u (s • (θ : Space n))
          ∂SecantSpectrum.surface n
      rw [← hcomp]
      refine integral_congr_ae (.of_forall fun θ => ?_)
      change ‖x - s • (θ : Space n)‖ ^ (-l) = ‖u - s • σ d (θ : Space n)‖ ^ (-l)
      congr 1
      have hsub_eq : σ d (x - s • (θ : Space n)) = u - s • σ d (θ : Space n) := by
        rw [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smul, hσx]
      calc ‖x - s • (θ : Space n)‖
          = ‖σ d (x - s • (θ : Space n))‖ := ((σ d).norm_map _).symm
        _ = ‖u - s • σ d (θ : Space n)‖ := congrArg norm hsub_eq

/-- Radiality of a full-space `L²` function fixed by all hyperplane reflections `σ e`. -/
private lemma exists_radial_ae_of_reflect_inv [NeZero n]
    {e₀ : Space n} (he₀ : ‖e₀‖ = 1)
    {v : Space n → ℝ} (_hv_meas : AEStronglyMeasurable v volume)
    (hv_loc : ∀ k : ℕ, IntegrableOn v {x : Space n | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1} volume)
    (hv_inv : ∀ e : Space n, e ≠ 0 → (fun x => v (σ e x)) =ᵐ[volume] v) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ x ∂volume, v x = g ‖x‖ := by
  let A : ℕ → Set (Space n) := fun k => {x | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hA_inv : ∀ k (e : Space n) (x : Space n), σ e x ∈ A k ↔ x ∈ A k := fun k e x => by
    simp only [A, Set.mem_ofPred_eq, (σ e).norm_map]
  -- Tent mollifier `φ m z = I_m⁻¹ * max (1 - (m + 1) * ‖z‖) 0`
  let ψ : ℕ → Space n → ℝ := fun m z => max (1 - ((m : ℝ) + 1) * ‖z‖) 0
  have hψ_cont : ∀ m : ℕ, Continuous (ψ m) := fun m => by unfold ψ; fun_prop
  have hψ_nn : ∀ (m : ℕ) z, 0 ≤ ψ m z := fun m z => le_max_right _ _
  have hψ_le1 : ∀ (m : ℕ) z, ψ m z ≤ 1 := fun m z => max_le (by have := norm_nonneg z; nlinarith) zero_le_one
  have hψ_zero : ∀ (m : ℕ) z, 1 / ((m : ℝ) + 1) ≤ ‖z‖ → ψ m z = 0 := fun m z hz => by
    unfold ψ
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : 1 ≤ ((m : ℝ) + 1) * ‖z‖ := by
      calc (1 : ℝ) = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by field_simp [hm1.ne']
        _ ≤ ((m : ℝ) + 1) * ‖z‖ := mul_le_mul_of_nonneg_left hz hm1.le
    exact max_eq_right (by linarith)
  have hψ_int : ∀ m : ℕ, Integrable (ψ m) volume := fun m => by
    refine (hψ_cont m).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space n) (1 / ((m : ℝ) + 1))) fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (hψ_zero m z (le_of_not_ge hlt))
  have hψ_pos : ∀ m : ℕ, 0 < ∫ z, ψ m z := fun m => by
    let r : ℝ := 1 / (2 * ((m : ℝ) + 1))
    have hr : 0 < r := by unfold r; positivity
    have hvol : 0 < (volume : Measure (Space n)).real (ball (0 : Space n) r) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
    have hlow : (1 / 2 : ℝ) * (volume : Measure (Space n)).real (ball (0 : Space n) r) ≤
        ∫ z in ball (0 : Space n) r, ψ m z := by
      calc (1 / 2 : ℝ) * (volume : Measure (Space n)).real (ball (0 : Space n) r)
          = ∫ _ in ball (0 : Space n) r, (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in ball (0 : Space n) r, ψ m z := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              (hψ_int m).integrableOn measurableSet_ball fun z hz => ?_
            rw [mem_ball_zero_iff] at hz
            unfold ψ
            refine le_trans ?_ (le_max_left _ _)
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have h1 : ((m : ℝ) + 1) * ‖z‖ ≤ ((m : ℝ) + 1) * r :=
              mul_le_mul_of_nonneg_left hz.le hm1.le
            have h2 : ((m : ℝ) + 1) * r = 1 / 2 := by unfold r; field_simp [hm1.ne']
            linarith
    have hle_all : (∫ z in ball (0 : Space n) r, ψ m z) ≤ ∫ z, ψ m z :=
      setIntegral_le_integral (hψ_int m) (.of_forall (hψ_nn m))
    exact (mul_pos (by norm_num) hvol).trans_le (hlow.trans hle_all)
  let φ : ℕ → Space n → ℝ := fun m z => (∫ w, ψ m w)⁻¹ * ψ m z
  have hφ_cont : ∀ m : ℕ, Continuous (φ m) := fun m => (hψ_cont m).const_mul _
  have hφ_nn : ∀ (m : ℕ) z, 0 ≤ φ m z := fun m z => mul_nonneg (inv_nonneg.mpr (hψ_pos m).le) (hψ_nn m z)
  have hφ_int : ∀ m : ℕ, Integrable (φ m) volume := fun m => (hψ_int m).const_mul _
  have hφ_one : ∀ m : ℕ, (∫ z, φ m z) = 1 := fun m => by
    simp only [φ, integral_const_mul]
    exact inv_mul_cancel₀ (hψ_pos m).ne'
  have hφ_enorm_one : ∀ m : ℕ, (∫⁻ z, ‖φ m z‖ₑ) = 1 := fun m => by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hφ_int m) (.of_forall (hφ_nn m))
    rw [hφ_one m, ENNReal.ofReal_one] at h1
    rw [h1]
    exact lintegral_congr fun z => Real.enorm_eq_ofReal (hφ_nn m z)
  have hφ_symm : ∀ (m : ℕ) (e : Space n) (z : Space n), φ m (σ e z) = φ m z := fun m e z => by
    simp only [φ, ψ, (σ e).norm_map]
  have hφ_zero : ∀ (m : ℕ) z, 1 / ((m : ℝ) + 1) ≤ ‖z‖ → φ m z = 0 := fun m z hz => by
    simp only [φ, hψ_zero m z hz, mul_zero]
  -- For each annulus `A k`, mollify `vk = (A k).indicator v` and extract a radial a.e. limit `gk`
  have h_annulus : ∀ k : ℕ, ∃ gk : ℝ → ℝ, Measurable gk ∧
      ∀ᵐ x ∂volume, (A k).indicator v x = gk ‖x‖ := by
    intro k
    let vk : Space n → ℝ := (A k).indicator v
    have hvk_int : Integrable vk volume := (hv_loc k).integrable_indicator (hA_meas k)
    let vk' : Space n → ℝ := hvk_int.1.mk vk
    have hvk'_meas : Measurable vk' := hvk_int.1.measurable_mk
    have hvk'_ae : vk =ᵐ[volume] vk' := hvk_int.1.ae_eq_mk
    have hvk'_int : Integrable vk' volume := hvk_int.congr hvk'_ae
    have hvk'_inv : ∀ e : Space n, e ≠ 0 → (fun x => vk' (σ e x)) =ᵐ[volume] vk' := fun e he => by
      have h1 : (fun x => vk (σ e x)) =ᵐ[volume] vk := by
        filter_upwards [hv_inv e he] with x hx
        simp only [vk, indicator, hA_inv k e x]
        split_ifs <;> [exact hx; rfl]
      have h2 : (fun x => vk (σ e x)) =ᵐ[volume] (fun x => vk' (σ e x)) :=
        (σ e).measurePreserving.quasiMeasurePreserving.ae_eq_comp hvk'_ae
      exact (h2.symm.trans h1).trans hvk'_ae
    let h : ℕ → Space n → ℝ := fun m x => ∫ z, φ m z * vk' (x - z)
    have hh_meas : ∀ m, Measurable (h m) := fun m => by
      have hprod : Measurable (fun p : Space n × Space n => φ m p.2 * vk' (p.1 - p.2)) :=
        ((hφ_cont m).measurable.comp measurable_snd).mul
          (hvk'_meas.comp (measurable_fst.sub measurable_snd))
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hh_inv : ∀ m (e : Space n), e ≠ 0 → ∀ x, h m (σ e x) = h m x := fun m e he x => by
      have hmp : MeasurePreserving (σ e) (volume : Measure (Space n)) volume := (σ e).measurePreserving
      have hemb := (σ e).toHomeomorph.measurableEmbedding
      have hcomp := hmp.integral_comp hemb (fun z => φ m z * vk' (σ e x - z))
      dsimp only [h]
      rw [← hcomp]
      refine integral_congr_ae ?_
      have hshift : (fun w => vk' (σ e (x - w))) =ᵐ[volume] (fun w => vk' (x - w)) :=
        (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).quasiMeasurePreserving.ae_eq_comp
          (hvk'_inv e he)
      filter_upwards [hshift] with w hw
      have hw' : vk' (σ e (x - w)) = vk' (x - w) := hw
      have hsub : σ e x - σ e w = σ e (x - w) := (map_sub (σ e) x w).symm
      rw [hφ_symm m e w, hsub, hw']
    have hh_rad : ∀ m x, h m x = h m (‖x‖ • e₀) := fun m x =>
      invariant_radial (h m) (hh_inv m) (by simp [norm_smul, he₀])
    -- L¹ convergence `h m → vk'` via continuity of translation in L¹
    have hL1_tendsto : Tendsto (fun m => eLpNorm (fun x => h m x - vk' x) 1 volume) atTop (𝓝 0) := by
      let F : Lp ℝ 1 (volume : Measure (Space n)) := (memLp_one_iff_integrable.mpr hvk'_int).toLp vk'
      have hF_ae : (F : Space n → ℝ) =ᵐ[volume] vk' :=
        (memLp_one_iff_integrable.mpr hvk'_int).coeFn_toLp
      let T : Space n → C(Space n, Space n) :=
        fun z => ⟨fun x => x - z, continuous_id.sub continuous_const⟩
      have hT_cont : Continuous T :=
        ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.sub continuous_fst)
      have hT_mp : ∀ z : Space n, MeasurePreserving (T z) (volume : Measure (Space n)) volume :=
        fun z => measurePreserving_sub_right volume z
      have hcont_lp : Continuous (fun z : Space n =>
          Lp.compMeasurePreserving (T z) (hT_mp z) F) :=
        Continuous.compMeasurePreservingLp continuous_const hT_cont hT_mp ENNReal.one_ne_top
      have hT0 : Lp.compMeasurePreserving (T 0) (hT_mp 0) F = F := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving F (hT_mp 0)] with x hx
        simpa [T] using hx
      have hnorm_lim : Tendsto (fun z : Space n =>
          ‖Lp.compMeasurePreserving (T z) (hT_mp z) F - F‖) (𝓝 (0 : Space n)) (𝓝 (0 : ℝ)) := by
        have hc := (hcont_lp.sub (continuous_const (y := F))).norm.tendsto 0
        simpa [hT0] using hc
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact Eventually.of_forall fun _ => le_top
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hnorm_lim ε.toReal hε_pos
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      filter_upwards [eventually_ge_atTop N] with m hm
      have hδm : 1 / ((m : ℝ) + 1) < δ := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h1 : 1 / δ < (m : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hm)
        rw [div_lt_iff₀ hm1]
        have h2 := (div_lt_iff₀ hδ_pos).mp h1
        linarith
      -- Estimate `eLpNorm (h m - vk') 1 = ∫⁻ x, ‖h m x - vk' x‖ₑ`
      rw [eLpNorm_one_eq_lintegral_enorm]
      have hpoint : ∀ x : Space n, ‖h m x - vk' x‖ₑ ≤
          ∫⁻ z, ‖φ m z‖ₑ * ‖vk' (x - z) - vk' x‖ₑ := fun x => by
        have hi1 : Integrable (fun z => φ m z * vk' (x - z)) volume := by
          have hsh : Integrable (fun z => vk' (x - z)) volume :=
            (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).integrable_comp_of_integrable hvk'_int
          refine hsh.bdd_mul (c := (∫ w, ψ m w)⁻¹) (hφ_cont m).aestronglyMeasurable
            (.of_forall fun z => ?_)
          rw [Real.norm_of_nonneg (hφ_nn m z)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (hψ_pos m).le) (hψ_le1 m z)
        have hi2 : Integrable (fun z => φ m z * vk' x) volume := (hφ_int m).mul_const _
        have hsub : h m x - vk' x = ∫ z, φ m z * (vk' (x - z) - vk' x) := by
          have : vk' x = ∫ z, φ m z * vk' x := by rw [integral_mul_const, hφ_one m, one_mul]
          calc h m x - vk' x
              = (∫ z, φ m z * vk' (x - z)) - ∫ z, φ m z * vk' x := by rw [← this]
            _ = ∫ z, (φ m z * vk' (x - z) - φ m z * vk' x) := (integral_sub hi1 hi2).symm
            _ = ∫ z, φ m z * (vk' (x - z) - vk' x) :=
                integral_congr_ae (.of_forall fun z => by ring)
        rw [hsub]
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
      calc ∫⁻ x, ‖h m x - vk' x‖ₑ
          ≤ ∫⁻ x, ∫⁻ z, ‖φ m z‖ₑ * ‖vk' (x - z) - vk' x‖ₑ := lintegral_mono hpoint
        _ = ∫⁻ z, ∫⁻ x, ‖φ m z‖ₑ * ‖vk' (x - z) - vk' x‖ₑ := by
            refine lintegral_lintegral_swap ?_
            have hm_pair : Measurable (fun p : Space n × Space n =>
                ‖φ m p.2‖ₑ * ‖vk' (p.1 - p.2) - vk' p.1‖ₑ) :=
              (((hφ_cont m).measurable.comp measurable_snd).enorm).mul
                (((hvk'_meas.comp (measurable_fst.sub measurable_snd)).sub
                  (hvk'_meas.comp measurable_fst)).enorm)
            exact hm_pair.aemeasurable
        _ = ∫⁻ z, ‖φ m z‖ₑ * ∫⁻ x, ‖vk' (x - z) - vk' x‖ₑ := by
            refine lintegral_congr fun z => lintegral_const_mul _
              (((hvk'_meas.comp (measurable_id.sub measurable_const)).sub hvk'_meas).enorm)
        _ ≤ ∫⁻ z, ‖φ m z‖ₑ * ε := by
            refine lintegral_mono fun z => ?_
            by_cases hz : 1 / ((m : ℝ) + 1) ≤ ‖z‖
            · rw [hφ_zero m z hz]; simp
            · push Not at hz
              refine mul_le_mul_right ?_ _
              have hzδ : dist z 0 < δ := by simpa [dist_zero_right] using hz.trans hδm
              have hlt := hδ hzδ
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
              have hnorm_eq : ‖Lp.compMeasurePreserving (T z) (hT_mp z) F - F‖ =
                  (∫⁻ x, ‖vk' (x - z) - vk' x‖ₑ).toReal := by
                rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
                congr 1
                refine lintegral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (T z) (hT_mp z) F) F,
                  Lp.coeFn_compMeasurePreserving F (hT_mp z), hF_ae,
                  (hT_mp z).quasiMeasurePreserving.ae_eq_comp hF_ae] with x hsub hcomp hfx hfzx
                dsimp only [T] at hcomp hfzx
                rw [hsub, Pi.sub_apply, hcomp, hfzx, hfx]
                simp only [Function.comp_apply, ContinuousMap.coe_mk]
              have hfin : ∫⁻ x, ‖vk' (x - z) - vk' x‖ₑ ≠ ∞ := by
                have hsh : Integrable (fun x => vk' (x - z)) volume :=
                  (hT_mp z).integrable_comp_of_integrable hvk'_int
                have hdiff := hsh.sub hvk'_int
                simpa [HasFiniteIntegral] using hdiff.2.ne
              rw [hnorm_eq] at hlt
              exact (ENNReal.toReal_le_toReal hfin hε_top).mp hlt.le
        _ = ε := by rw [lintegral_mul_const _ (hφ_cont m).measurable.enorm, hφ_enorm_one m, one_mul]
    have htm : TendstoInMeasure volume h atTop vk' :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (fun m => (hh_meas m).aestronglyMeasurable)
        hvk'_meas.aestronglyMeasurable hL1_tendsto
    obtain ⟨ns, _, hns_ae⟩ := htm.exists_seq_tendsto_ae
    let gk : ℝ → ℝ := limsupReal (fun j r => h (ns j) (r • e₀))
    have hgk_meas : Measurable gk :=
      measurable_limsupReal fun j => (hh_meas (ns j)).comp (measurable_id.smul_const e₀)
    refine ⟨gk, hgk_meas, ?_⟩
    filter_upwards [hvk'_ae, hns_ae] with x hx hlim
    change vk x = gk ‖x‖
    rw [hx]
    have hlim' : Tendsto (fun j => h (ns j) (‖x‖ • e₀)) atTop (𝓝 (vk' x)) :=
      hlim.congr fun j => hh_rad (ns j) x
    exact (limsupReal_eq_of_tendsto hlim').symm
  choose gk hgk_meas hgk_ae using h_annulus
  let g : ℝ → ℝ := limsupReal gk
  have hg_meas : Measurable g := measurable_limsupReal hgk_meas
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [ae_all_iff.mpr hgk_ae, (volume : Measure (Space n)).ae_ne 0] with x hx hx0
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hev : ∀ᶠ k : ℕ in atTop, gk k ‖x‖ = v x := by
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt ‖x‖
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (1 / ‖x‖)
    filter_upwards [eventually_ge_atTop (max K₁ K₂)] with k hk
    have hk1 : (K₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_max_le_left hk
    have hk2 : (K₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_max_le_right hk
    have hmem : x ∈ A k := by
      refine ⟨?_, by linarith⟩
      have h1 : 1 / ‖x‖ < (k : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have := (div_lt_iff₀ hnorm_pos).mp h1
      linarith
    have hxk := hx k
    rw [indicator_of_mem hmem] at hxk
    exact hxk.symm
  have hlim : Tendsto (fun k => gk k ‖x‖) atTop (𝓝 (v x)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact (limsupReal_eq_of_tendsto hlim).symm

/-- Bundled centered, radial, regular, finite-energy solution pair `(U, V)` of the critical
Stein–Weiss / HLS system (covers both weighted `0 < β + γ` and unweighted `β = γ = 0`,
and all orders `0 < α < n`). -/
structure CenteredSolution {n : ℕ} (E : Exponents n) where
  U : Space n → ℝ
  V : Space n → ℝ
  regU : MovingPlanes.Regular U
  regV : MovingPlanes.Regular V
  memU : MemLp U (ENNReal.ofReal (E.P + 1)) volume
  memV : MemLp V (ENNReal.ofReal (E.Q + 1)) volume
  rowU : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U V
  rowV : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V U
  physU : MovingPlanes.PhysicalFacts E.a E.β E.P U (MovingPlanes.X ((n : ℝ) - E.α) E.γ E.Q V)
  physV : MovingPlanes.PhysicalFacts E.b E.γ E.Q V (MovingPlanes.X ((n : ℝ) - E.α) E.β E.P U)

/-- Construct a `CenteredSolution E` from any unweighted positive finite-energy solution `E.solves z`. -/
theorem CenteredSolution.ofUnweighted (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    {z : Pair n} (hz : E.solves z) :
    ∃ (x₀ : Space n) (S : CenteredSolution E),
      (fun x => z.1 (x + x₀)) =ᵐ[volume] S.U ∧
      (fun x => z.2 (x + x₀)) =ᵐ[volume] S.V ∧
      Continuous S.U ∧ Continuous S.V ∧
      (∀ x, 0 < S.U x) ∧ (∀ x, 0 < S.V x) ∧
      MemLp S.U ∞ volume ∧ MemLp S.V ∞ volume := by
  obtain ⟨x₀, U, V, hUae, hVae, hUc, hVc, hUpos, hVpos, hUtop, hVtop, _, _, _, _,
    hrowU, hrowV, hphysU, hphysV⟩ := unweighted_solutions E hβ hγ hz
  have hmemU : MemLp U (ENNReal.ofReal (E.P + 1)) volume :=
    (hz.2.1.comp_measurePreserving (measurePreserving_add_right volume x₀)).ae_eq hUae
  have hmemV : MemLp V (ENNReal.ofReal (E.Q + 1)) volume :=
    (hz.2.2.1.comp_measurePreserving (measurePreserving_add_right volume x₀)).ae_eq hVae
  refine ⟨x₀, ⟨U, V, hphysU.1, hphysV.1, hmemU, hmemV,
    hβ ▸ hγ ▸ hrowU, hβ ▸ hγ ▸ hrowV, hβ ▸ hγ ▸ hphysU, hβ ▸ hγ ▸ hphysV⟩,
    hUae, hVae, hUc, hVc, hUpos, hVpos, hUtop, hVtop⟩

/-- Construct a `CenteredSolution E` from any weighted positive finite-energy solution `E.solves z`. -/
theorem CenteredSolution.ofWeighted (E : Exponents n) (hw : 0 < E.β + E.γ)
    {z : Pair n} (hz : E.solves z) :
    ∃ S : CenteredSolution E, z.1 =ᵐ[volume] S.U ∧ z.2 =ᵐ[volume] S.V := by
  obtain ⟨U, V, hUae, hVae, hrowU, hrowV, hphysU, hphysV⟩ :=
    MovingPlanes.weighted_solutions E hw hz
  exact ⟨⟨U, V, hphysU.1, hphysV.1, hz.2.1.ae_eq hUae, hz.2.2.1.ae_eq hVae,
    hrowU, hrowV, hphysU, hphysV⟩, hUae, hVae⟩

namespace CenteredSolution

variable {E : Exponents n}

def swap (S : CenteredSolution E) : CenteredSolution (swapExp E) where
  U := S.V
  V := S.U
  regU := S.regV
  regV := S.regU
  memU := S.memV
  memV := S.memU
  rowU := S.rowV
  rowV := S.rowU
  physU := S.physV
  physV := S.physU

lemma dim_ge_one (_S : CenteredSolution E) : 1 ≤ n := by exact_mod_cast E.admissible.dim

lemma neZero (S : CenteredSolution E) : NeZero n := ⟨Nat.ne_of_gt S.dim_ge_one⟩

lemma ids (_S : CenteredSolution E) : Riesz.Identities n E.α E.β E.γ E.p E.r E.P E.Q E.a E.b :=
  Riesz.steinWeiss E.admissible

def pole (_S : CenteredSolution E) : Space n := SecantSpectrum.standardPole n

lemma pole_norm (S : CenteredSolution E) : ‖S.pole‖ = 1 :=
  SecantSpectrum.standardPole_unit S.dim_ge_one

def l (_S : CenteredSolution E) : ℝ := (n : ℝ) - E.α

lemma l_pos (S : CenteredSolution E) : 0 < S.l := sub_pos.mpr E.admissible.subdim

lemma l_lt_n (S : CenteredSolution E) : S.l < n := by unfold l; linarith [E.admissible.order]

variable (S : CenteredSolution E)

def uLog : ℝ → ℝ := MovingPlanes.logRay E.a S.pole S.U
def vLog : ℝ → ℝ := MovingPlanes.logRay E.b S.pole S.V
def G : ℝ → ℝ := MovingPlanes.sphericalLag S.l (E.a - E.β) (E.b - E.γ) S.pole
def Xray : ℝ → ℝ := MovingPlanes.ray S.pole (MovingPlanes.X S.l E.γ E.Q S.V)
def Yray : ℝ → ℝ := MovingPlanes.ray S.pole (MovingPlanes.X S.l E.β E.P S.U)

def engU : Measure (Space n) := MovingPlanes.energyMeasure S.U (E.P + 1)
def engV : Measure (Space n) := MovingPlanes.energyMeasure S.V (E.Q + 1)

lemma finite_engU : IsFiniteMeasure S.engU := by
  have hp : 0 < E.P + 1 := by linarith [S.ids.P_pos]
  refine ⟨?_⟩
  rw [engU, MovingPlanes.energyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlt := S.memU.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le] at hlt
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
  exact lt_irrefl ∞ hlt

lemma finite_engV : IsFiniteMeasure S.engV := S.swap.finite_engU

def mass : ℝ := S.engU.real univ

lemma engU_real_univ : S.engU.real univ = ∫ x, S.U x ^ (E.P + 1) := by
  have := S.neZero
  have hp : 0 < E.P + 1 := by linarith [S.ids.P_pos]
  rw [engU, MovingPlanes.energyMeasure, Measure.real,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hfin : (∫⁻ x, ‖S.U x‖ₑ ^ (E.P + 1)) ≠ ∞ := by
    have hlt := S.finite_engU.measure_univ_lt_top
    rw [engU, MovingPlanes.energyMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hlt
    exact hlt.ne
  have heq : (∫⁻ x, ‖S.U x‖ₑ ^ (E.P + 1)) = ∫⁻ x, ENNReal.ofReal (S.U x ^ (E.P + 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
    have hux : 0 < S.U x := S.regU.pos x hx
    rw [Real.enorm_eq_ofReal hux.le, ← ENNReal.ofReal_rpow_of_nonneg hux.le hp.le]
  rw [heq]
  have hint : Integrable (fun x => S.U x ^ (E.P + 1)) volume := by
    refine ⟨(S.regU.meas.pow_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : (∫⁻ x, ‖S.U x ^ (E.P + 1)‖ₑ) = ∫⁻ x, ‖S.U x‖ₑ ^ (E.P + 1) := by
      refine lintegral_congr_ae ?_
      filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
      have hux : 0 < S.U x := S.regU.pos x hx
      rw [Real.enorm_eq_ofReal (rpow_nonneg hux.le _), Real.enorm_eq_ofReal hux.le,
        ENNReal.ofReal_rpow_of_nonneg hux.le hp.le]
    rw [this]
    exact hfin.lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((volume.ae_ne 0).mono fun x hx => rpow_nonneg (S.regU.pos x hx).le _),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
      ((volume.ae_ne 0).mono fun x hx => rpow_nonneg (S.regU.pos x hx).le _))]

lemma mass_pos : 0 < S.mass := by
  have := S.neZero
  have hp : 0 < E.P + 1 := by linarith [S.ids.P_pos]
  rw [mass, Measure.real]
  refine ENNReal.toReal_pos ?_ S.finite_engU.measure_univ_lt_top.ne
  intro h0
  rw [engU, MovingPlanes.energyMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_eq_zero_iff (S.regU.meas.enorm.pow_const _)] at h0
  have h1 : ∀ᵐ x ∂(volume : Measure (Space n)), False := by
    filter_upwards [h0, (volume : Measure (Space n)).ae_ne 0] with x hx hx0
    have hpos : 0 < ‖S.U x‖ₑ ^ (E.P + 1) :=
      ENNReal.rpow_pos (pos_iff_ne_zero.mpr (enorm_ne_zero.mpr (S.regU.pos x hx0).ne')) enorm_ne_top
    exact hpos.ne' hx
  have huniv : (volume : Measure (Space n)) univ = 0 := by
    rw [ae_iff] at h1
    simp at h1
  have hpos_univ : (0 : ℝ≥0∞) < (volume : Measure (Space n)) univ :=
    (Metric.measure_ball_pos volume (0 : Space n) one_pos).trans_le (measure_mono (subset_univ _))
  exact hpos_univ.ne' huniv

lemma mass_eq : S.engU.real univ = S.engV.real univ := by
  have := S.neZero
  have hids := S.ids
  have hp1 : 1 < E.p := hids.p_gt
  have hr1 : 1 < E.r := hids.r_gt
  have hP0 : 0 < E.P := hids.P_pos
  have hQ0 : 0 < E.Q := hids.Q_pos
  have hPp : E.P * E.p = E.P + 1 := by
    have hpm : 0 < E.p - 1 := sub_pos.mpr hp1
    unfold Exponents.P; field_simp [hpm.ne']; ring
  have hQr : E.Q * E.r = E.Q + 1 := by
    have hrm : 0 < E.r - 1 := sub_pos.mpr hr1
    unfold Exponents.Q; field_simp [hrm.ne']; ring
  have hfin : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hcrit : Riesz.Critical (Module.finrank ℝ (Space n)) E.α E.β E.γ E.p E.r := by
    simpa only [hfin] using E.admissible
  let f₁ : Space n → ℝ := fun x => S.U x ^ E.P
  let f₂ : Space n → ℝ := fun y => S.V y ^ E.Q
  have hf₁ : MemLp f₁ (ENNReal.ofReal E.p) volume := by
    have hm := memLp_norm_rpow_exact (show 0 < E.p by linarith) hP0
      (by rw [mul_comm, hPp]; exact S.memU : MemLp S.U (ENNReal.ofReal (E.p * E.P)) volume)
    refine hm.1.ae_eq ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
    dsimp only [f₁]
    rw [Real.norm_of_nonneg (S.regU.pos x hx).le]
  have hf₂ : MemLp f₂ (ENNReal.ofReal E.r) volume := by
    have hm := memLp_norm_rpow_exact (show 0 < E.r by linarith) hQ0
      (by rw [mul_comm, hQr]; exact S.memV : MemLp S.V (ENNReal.ofReal (E.r * E.Q)) volume)
    refine hm.1.ae_eq ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    dsimp only [f₂]
    rw [Real.norm_of_nonneg (S.regV.pos y hy).le]
  have hadj := SteinWeiss.adjoint hcrit hf₁ hf₂
  have hL : (∫ x, f₁ x * SteinWeiss.weighted (volume : Measure (Space n)) E.α E.β E.γ f₂ x) =
      ∫ x, S.U x ^ (E.P + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
    have hsw : SteinWeiss.weighted (volume : Measure (Space n)) E.α E.β E.γ f₂ x = S.U x := by
      rw [S.rowU x hx]
      unfold SteinWeiss.weighted MovingPlanes.X MovingPlanes.source riesz
      simp only [hfin, neg_sub, f₂]
      congr 1
      refine integral_congr_ae (.of_forall fun y => by ring)
    rw [hsw]
    dsimp only [f₁]
    rw [rpow_add_one (S.regU.pos x hx).ne']
  have hR : (∫ y, f₂ y * SteinWeiss.weighted (volume : Measure (Space n)) E.α E.γ E.β f₁ y) =
      ∫ y, S.V y ^ (E.Q + 1) := by
    refine integral_congr_ae ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    have hsw : SteinWeiss.weighted (volume : Measure (Space n)) E.α E.γ E.β f₁ y = S.V y := by
      rw [S.rowV y hy]
      unfold SteinWeiss.weighted MovingPlanes.X MovingPlanes.source riesz
      simp only [hfin, neg_sub, f₁]
      congr 1
      refine integral_congr_ae (.of_forall fun x => by ring)
    rw [hsw]
    dsimp only [f₂]
    rw [rpow_add_one (S.regV.pos y hy).ne']
  change S.engU.real univ = S.swap.engU.real univ
  rw [S.engU_real_univ, S.swap.engU_real_univ, ← hL]
  change (∫ x, f₁ x * SteinWeiss.weighted (volume : Measure (Space n)) E.α E.β E.γ f₂ x) =
    ∫ y, S.V y ^ (E.Q + 1)
  rw [← hR]
  exact hadj

lemma swap_mass : S.swap.mass = S.mass := S.mass_eq.symm

def cylMass : ℝ := S.mass / (SecantSpectrum.surface n).real univ

lemma cylMass_pos : 0 < S.cylMass :=
  div_pos S.mass_pos (SecantSpectrum.surface_pos S.dim_ge_one)

lemma swap_cylMass : S.swap.cylMass = S.cylMass := by
  unfold cylMass; rw [S.swap_mass]

def probU : Measure (Space n) := (ENNReal.ofReal S.mass)⁻¹ • S.engU
def probV : Measure (Space n) := (ENNReal.ofReal S.mass)⁻¹ • S.engV

lemma swap_probU : S.swap.probU = S.probV := by
  unfold probU probV
  rw [S.swap_mass]
  rfl

lemma swap_probV : S.swap.probV = S.probU := by
  unfold probU probV
  rw [S.swap_mass]
  rfl

lemma probU_eq_withDensity :
    S.probU = volume.withDensity (fun x => (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1)) := by
  rw [probU, engU, MovingPlanes.energyMeasure, ← withDensity_smul _ (S.regU.meas.enorm.pow_const _)]
  rfl

lemma probV_eq_withDensity :
    S.probV = volume.withDensity (fun y => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) := by
  rw [← S.swap_probU, S.swap.probU_eq_withDensity, S.swap_mass]; rfl

lemma probU_prob : IsProbabilityMeasure S.probU := by
  refine ⟨?_⟩
  rw [probU, Measure.smul_apply, smul_eq_mul]
  have hfin := S.finite_engU.measure_univ_lt_top.ne
  have hm : ENNReal.ofReal S.mass = S.engU univ := by
    rw [mass, Measure.real, ENNReal.ofReal_toReal hfin]
  rw [hm]
  exact ENNReal.inv_mul_cancel (by rw [← hm]; exact (ENNReal.ofReal_pos.mpr S.mass_pos).ne') hfin

lemma probV_prob : IsProbabilityMeasure S.probV := by
  rw [← S.swap_probU]; exact S.swap.probU_prob

lemma probU_ac : S.probU ≪ volume := by
  rw [S.probU_eq_withDensity]; exact withDensity_absolutelyContinuous _ _

lemma probV_ac : S.probV ≪ volume := by
  rw [← S.swap_probU]; exact S.swap.probU_ac

lemma volume_ac_probU : volume ≪ S.probU := by
  have := S.neZero
  rw [S.probU_eq_withDensity]
  refine Compactness.ac_withDensity_of_pos
    (measurable_const.mul (S.regU.meas.enorm.pow_const _)) ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with x hx
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (enorm_ne_zero.mpr (S.regU.pos x hx).ne')) enorm_ne_top).ne'

lemma volume_ac_probV : volume ≪ S.probV := by
  rw [← S.swap_probU]; exact S.swap.volume_ac_probU

lemma probU_nullSingleton : NullSingletonClass S.probU := by
  have := S.neZero
  exact ⟨fun x => S.probU_ac (measure_singleton x)⟩

lemma probV_nullSingleton : NullSingletonClass S.probV := by
  rw [← S.swap_probU]; exact S.swap.probU_nullSingleton

lemma probU_openPos : Measure.IsOpenPosMeasure S.probU :=
  ⟨fun _U hU hne => fun h0 => (hU.measure_pos volume hne).ne' (S.volume_ac_probU h0)⟩

lemma probV_openPos : Measure.IsOpenPosMeasure S.probV := by
  rw [← S.swap_probU]; exact S.swap.probU_openPos

def fullKernel (x y : Space n) : ℝ :=
  S.mass * MovingPlanes.conditionalKernel S.l E.β E.γ S.U S.V x y

lemma fullKernel_swap (x y : Space n) :
    S.swap.fullKernel y x = S.fullKernel x y := by
  unfold fullKernel MovingPlanes.conditionalKernel riesz
  rw [S.swap_mass, norm_sub_rev y x]
  dsimp only [swap, l, swapExp]
  ring

lemma fullKernel_meas : Measurable (Function.uncurry S.fullKernel) := by
  have hU := S.regU.meas
  have hV := S.regV.meas
  unfold Function.uncurry fullKernel MovingPlanes.conditionalKernel riesz
  fun_prop

lemma fullKernel_nonneg_of_ne {x y : Space n} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ S.fullKernel x y := by
  unfold fullKernel MovingPlanes.conditionalKernel riesz
  exact mul_nonneg S.mass_pos.le (div_nonneg
    (mul_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg (norm_nonneg _) _))
      (rpow_nonneg (norm_nonneg _) _))
    (mul_pos (S.regU.pos x hx) (S.regV.pos y hy)).le)

lemma fullKernel_integral_row {x : Space n} (hx : x ≠ 0) (k : Space n → ℝ) :
    (∫ y, S.fullKernel x y * k y ∂S.probV) =
      (MovingPlanes.X S.l E.γ E.Q S.V x)⁻¹ *
        ∫ y, riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y * k y := by
  have := S.neZero
  have hQ : 0 < E.Q := S.ids.Q_pos
  have hXpos : 0 < MovingPlanes.X S.l E.γ E.Q S.V x := by
    have h1 := S.rowU x hx
    have hux := S.regU.pos x hx
    have hnorm : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnorm.le hle).not_gt (h1 ▸ hux)
  have hd_meas : Measurable (fun y : Space n => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  rw [S.probV_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hd_meas
    (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) enorm_ne_top))]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
  have hVy : 0 < S.V y := S.regV.pos y hy
  have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)).toReal =
      S.mass⁻¹ * S.V y ^ (E.Q + 1) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
      ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVy.le, ENNReal.toReal_ofReal hVy.le]
  rw [smul_eq_mul, hden]
  unfold fullKernel MovingPlanes.conditionalKernel MovingPlanes.source
  have hrowU : S.U x = ‖x‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V x := S.rowU x hx
  rw [hrowU, rpow_add_one hVy.ne']
  have hnx : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx) _
  field_simp [S.mass_pos.ne', hXpos.ne', hVy.ne', hnx.ne']

lemma fullKernel_row {x : Space n} (hx : x ≠ 0) :
    Integrable (S.fullKernel x) S.probV ∧ (∫ y, S.fullKernel x y ∂S.probV) = 1 ∧
      (∫⁻ y, ‖S.fullKernel x y‖ₑ ∂S.probV) = 1 := by
  have := S.neZero
  have := S.probV_nullSingleton
  have hQ : 0 < E.Q := S.ids.Q_pos
  have hXpos : 0 < MovingPlanes.X S.l E.γ E.Q S.V x := by
    have h1 := S.rowU x hx
    have hux := S.regU.pos x hx
    have hnorm : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnorm.le hle).not_gt (h1 ▸ hux)
  have hrow_int : Integrable (fun y => riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y) volume := by
    by_contra hni
    have h0 : MovingPlanes.X S.l E.γ E.Q S.V x = 0 := integral_undef hni
    linarith
  have hd_meas : Measurable (fun y : Space n => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  have hi : Integrable (S.fullKernel x) S.probV := by
    rw [S.probV_eq_withDensity]
    refine (integrable_withDensity_iff_integrable_smul₀' hd_meas.aemeasurable
      (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) enorm_ne_top))).mpr ?_
    refine (hrow_int.const_mul (MovingPlanes.X S.l E.γ E.Q S.V x)⁻¹).congr ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    have hVy : 0 < S.V y := S.regV.pos y hy
    have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)).toReal =
        S.mass⁻¹ * S.V y ^ (E.Q + 1) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
        ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVy.le, ENNReal.toReal_ofReal hVy.le]
    rw [smul_eq_mul, hden]
    unfold fullKernel MovingPlanes.conditionalKernel MovingPlanes.source
    have hrowU : S.U x = ‖x‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V x := S.rowU x hx
    rw [hrowU, rpow_add_one hVy.ne']
    have hnx : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos (norm_pos_iff.mpr hx) _
    field_simp [S.mass_pos.ne', hXpos.ne', hVy.ne', hnx.ne']
  have h1 : (∫ y, S.fullKernel x y ∂S.probV) = 1 := by
    have := S.fullKernel_integral_row hx (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    exact inv_mul_cancel₀ hXpos.ne'
  have hnn : 0 ≤ᵐ[S.probV] S.fullKernel x :=
    (S.probV.ae_ne 0).mono fun y hy => S.fullKernel_nonneg_of_ne hx hy
  have h2 : (∫⁻ y, ‖S.fullKernel x y‖ₑ ∂S.probV) = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hi hnn
    rw [h1, ENNReal.ofReal_one] at hof
    rw [hof]
    exact lintegral_congr_ae (hnn.mono fun y hy => Real.enorm_eq_ofReal hy)
  exact ⟨hi, h1, h2⟩

lemma fullKernel_row_enorm :
    ∀ᵐ x ∂S.probU, ∫⁻ y, ‖S.fullKernel x y‖ₑ ∂S.probV ≤ 1 := by
  have := S.probU_nullSingleton
  filter_upwards [S.probU.ae_ne 0] with x hx
  exact (S.fullKernel_row hx).2.2.le

lemma fullKernel_col_enorm :
    ∀ᵐ y ∂S.probV, ∫⁻ x, ‖S.fullKernel x y‖ₑ ∂S.probU ≤ 1 := by
  have := S.probV_nullSingleton
  filter_upwards [S.probV.ae_ne 0] with y hy
  have h := (S.swap.fullKernel_row hy).2.2
  rw [S.swap_probV] at h
  simp_rw [S.fullKernel_swap] at h
  exact h.le

def fullOp : Lp ℝ 2 S.probV →L[ℝ] Lp ℝ 2 S.probU :=
  have := S.probU_prob
  have := S.probV_prob
  Compactness.schurOp S.fullKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top S.fullKernel_row_enorm S.fullKernel_col_enorm

lemma fullOp_represents : Compactness.RepresentsGen S.fullOp S.fullKernel :=
  have := S.probU_prob
  have := S.probV_prob
  Compactness.schurOp_representsGen S.fullKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top S.fullKernel_row_enorm S.fullKernel_col_enorm

lemma fullOp_adj_represents :
    Compactness.RepresentsGen (S.fullOp†) (Function.swap S.fullKernel) :=
  have := S.probU_prob
  have := S.probV_prob
  schurOp_adjoint_representsGen S.fullKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top S.fullKernel_row_enorm S.fullKernel_col_enorm

lemma norm_fullOp_le_one : ‖S.fullOp‖ ≤ 1 := by
  have := S.probU_prob
  have := S.probV_prob
  unfold fullOp
  simpa using Compactness.norm_schurOp_le S.fullKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top S.fullKernel_row_enorm S.fullKernel_col_enorm

/-- Linearized kernel `ker(I - PQ · C C*)` on the physical energy Hilbert space `Lp ℝ 2 S.probU`. -/
def linKer : Submodule ℝ (Lp ℝ 2 S.probU) :=
  LinearMap.ker (ContinuousLinearMap.id ℝ (Lp ℝ 2 S.probU) -
    (E.P * E.Q) • (S.fullOp.comp (S.fullOp†))).toLinearMap

lemma mem_linKer_iff {v : Lp ℝ 2 S.probU} :
    v ∈ S.linKer ↔ v = (E.P * E.Q) • S.fullOp ((S.fullOp†) v) := by
  change (ContinuousLinearMap.id ℝ (Lp ℝ 2 S.probU) -
    (E.P * E.Q) • (S.fullOp.comp (S.fullOp†))) v = 0 ↔ _
  simp [sub_eq_zero]

/-- Reflection `σ e` preserves `S.probU` by radiality of `S.U`. -/
lemma mp_reflectU (e : Space n) : MeasurePreserving (σ e) S.probU S.probU := by
  have hmp : MeasurePreserving (σ e) (volume : Measure (Space n)) volume := (σ e).measurePreserving
  have hdens : ∀ x, (ENNReal.ofReal S.mass)⁻¹ * ‖S.U (σ e x)‖ₑ ^ (E.P + 1) =
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1) := fun x => by
    have hUeq : S.U (σ e x) = S.U x := S.physU.2.1.1 ((σ e).norm_map x)
    rw [hUeq]
  rw [S.probU_eq_withDensity]
  refine ⟨(σ e).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (σ e).continuous.measurable hs,
    withDensity_apply _ ((σ e).continuous.measurable hs), withDensity_apply _ hs]
  have hcomp := hmp.setLIntegral_comp_preimage_emb (σ e).toHomeomorph.measurableEmbedding
    (fun x => (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1)) s
  rw [← hcomp]
  exact setLIntegral_congr_fun ((σ e).continuous.measurable hs) fun x _ => (hdens x).symm

lemma mp_reflectV (e : Space n) : MeasurePreserving (σ e) S.probV S.probV := by
  rw [← S.swap_probU]; exact S.swap.mp_reflectU e

def reflectIso (e : Space n) : Lp ℝ 2 S.probU ≃ₗᵢ[ℝ] Lp ℝ 2 S.probU where
  toLinearEquiv :=
    { toFun := lpCompLI (σ e) (S.mp_reflectU e)
      invFun := lpCompLI (σ e) (S.mp_reflectU e)
      map_add' := map_add (lpCompLI (σ e) (S.mp_reflectU e))
      map_smul' := map_smul (lpCompLI (σ e) (S.mp_reflectU e))
      left_inv := fun v => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v) (S.mp_reflectU e),
          (S.mp_reflectU e).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving v (S.mp_reflectU e))] with x hx1 hx2
        change (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e)
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v)) x = v x
        have hx2' : (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v) (σ e x) = v (σ e (σ e x)) := hx2
        rw [hx1, Function.comp_apply, hx2', reflect_twice]
      right_inv := fun v => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v) (S.mp_reflectU e),
          (S.mp_reflectU e).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving v (S.mp_reflectU e))] with x hx1 hx2
        change (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e)
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v)) x = v x
        have hx2' : (Lp.compMeasurePreserving (σ e) (S.mp_reflectU e) v) (σ e x) = v (σ e (σ e x)) := hx2
        rw [hx1, Function.comp_apply, hx2', reflect_twice] }
  norm_map' := (lpCompLI (σ e) (S.mp_reflectU e)).norm_map'

def reflectIsoV (e : Space n) : Lp ℝ 2 S.probV ≃ₗᵢ[ℝ] Lp ℝ 2 S.probV where
  toLinearEquiv :=
    { toFun := lpCompLI (σ e) (S.mp_reflectV e)
      invFun := lpCompLI (σ e) (S.mp_reflectV e)
      map_add' := map_add (lpCompLI (σ e) (S.mp_reflectV e))
      map_smul' := map_smul (lpCompLI (σ e) (S.mp_reflectV e))
      left_inv := fun v => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v) (S.mp_reflectV e),
          (S.mp_reflectV e).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving v (S.mp_reflectV e))] with x hx1 hx2
        change (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e)
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v)) x = v x
        have hx2' : (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v) (σ e x) = v (σ e (σ e x)) := hx2
        rw [hx1, Function.comp_apply, hx2', reflect_twice]
      right_inv := fun v => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v) (S.mp_reflectV e),
          (S.mp_reflectV e).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving v (S.mp_reflectV e))] with x hx1 hx2
        change (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e)
          (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v)) x = v x
        have hx2' : (Lp.compMeasurePreserving (σ e) (S.mp_reflectV e) v) (σ e x) = v (σ e (σ e x)) := hx2
        rw [hx1, Function.comp_apply, hx2', reflect_twice] }
  norm_map' := (lpCompLI (σ e) (S.mp_reflectV e)).norm_map'

lemma reflectIso_ae (e : Space n) (v : Lp ℝ 2 S.probU) :
    ∀ᵐ x ∂S.probU, (S.reflectIso e v) x = v (σ e x) :=
  Lp.coeFn_compMeasurePreserving v (S.mp_reflectU e)

lemma reflectIsoV_ae (e : Space n) (w : Lp ℝ 2 S.probV) :
    ∀ᵐ y ∂S.probV, (S.reflectIsoV e w) y = w (σ e y) :=
  Lp.coeFn_compMeasurePreserving w (S.mp_reflectV e)

lemma reflectIso_twice (e : Space n) (v : Lp ℝ 2 S.probU) :
    S.reflectIso e (S.reflectIso e v) = v :=
  (S.reflectIso e).symm_apply_apply v

lemma reflectIsoV_twice (e : Space n) (w : Lp ℝ 2 S.probV) :
    S.reflectIsoV e (S.reflectIsoV e w) = w :=
  (S.reflectIsoV e).symm_apply_apply w

lemma reflectIso_fullOp (e : Space n) (w : Lp ℝ 2 S.probV) :
    S.reflectIso e (S.fullOp w) = S.fullOp (S.reflectIsoV e w) := by
  apply Lp.ext
  have h1 := S.reflectIso_ae e (S.fullOp w)
  have h2 := (S.mp_reflectU e).quasiMeasurePreserving.ae_eq_comp
    ((S.fullOp_represents w).mono fun x hx => hx.2)
  have h3 := S.fullOp_represents (S.reflectIsoV e w)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hx2' : (S.fullOp w) (σ e x) = ∫ y, S.fullKernel (σ e x) y * w y ∂S.probV := hx2
  rw [hx1, hx2', hx3.2]
  have hemb := (σ e).toHomeomorph.measurableEmbedding
  have hcomp := (S.mp_reflectV e).integral_comp hemb (fun y => S.fullKernel (σ e x) y * w y)
  rw [← hcomp]
  refine integral_congr_ae ?_
  filter_upwards [S.reflectIsoV_ae e w] with y hy
  rw [hy]
  congr 1
  unfold fullKernel MovingPlanes.conditionalKernel riesz
  rw [S.physU.2.1.1 ((σ e).norm_map x), S.physV.2.1.1 ((σ e).norm_map y),
    (σ e).norm_map x, (σ e).norm_map y, ← (σ e).map_sub x y, (σ e).norm_map]

lemma reflectIsoV_fullOp_adj (e : Space n) (v : Lp ℝ 2 S.probU) :
    S.reflectIsoV e ((S.fullOp†) v) = (S.fullOp†) (S.reflectIso e v) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hsym : ⟪S.reflectIsoV e ((S.fullOp†) v), w⟫_ℝ =
      ⟪(S.fullOp†) v, S.reflectIsoV e w⟫_ℝ := by
    have := (S.reflectIsoV e).inner_map_map ((S.fullOp†) v) (S.reflectIsoV e w)
    rwa [S.reflectIsoV_twice e w] at this
  rw [hsym, ContinuousLinearMap.adjoint_inner_left, ← S.reflectIso_fullOp e w]
  have := (S.reflectIso e).inner_map_map v (S.reflectIso e (S.fullOp w))
  rw [S.reflectIso_twice e (S.fullOp w)] at this
  exact this.symm

lemma linKer_invariant (e : Space n) (v : Lp ℝ 2 S.probU) (hv : v ∈ S.linKer) :
    S.reflectIso e v ∈ S.linKer := by
  rw [S.mem_linKer_iff] at hv ⊢
  calc S.reflectIso e v
      = S.reflectIso e ((E.P * E.Q) • S.fullOp ((S.fullOp†) v)) := congrArg (S.reflectIso e) hv
    _ = (E.P * E.Q) • S.reflectIso e (S.fullOp ((S.fullOp†) v)) := map_smul _ _ _
    _ = (E.P * E.Q) • S.fullOp (S.reflectIsoV e ((S.fullOp†) v)) := by rw [S.reflectIso_fullOp]
    _ = (E.P * E.Q) • S.fullOp ((S.fullOp†) (S.reflectIso e v)) := by rw [S.reflectIsoV_fullOp_adj]

/-! ### Radial pushforward `(radMu, radNu)` and isometric pullback `(pullU, pullV)` -/

def radMu : Measure ℝ := S.probU.map norm
def radNu : Measure ℝ := S.probV.map norm

lemma swap_radMu : S.swap.radMu = S.radNu := by
  unfold radMu radNu; rw [S.swap_probU]

lemma swap_radNu : S.swap.radNu = S.radMu := by
  unfold radMu radNu; rw [S.swap_probV]

lemma radMu_prob : IsProbabilityMeasure S.radMu :=
  have := S.probU_prob
  Measure.isProbabilityMeasure_map measurable_norm.aemeasurable

lemma radNu_prob : IsProbabilityMeasure S.radNu := by
  rw [← S.swap_radMu]; exact S.swap.radMu_prob

lemma radMu_eq_withDensity :
    S.radMu = volume.withDensity (fun r : ℝ =>
      if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) else 0) := by
  have := S.neZero
  have hsurf_pos : 0 < (SecantSpectrum.surface n).real univ :=
    SecantSpectrum.surface_pos S.dim_ge_one
  have hsurf_ne : SecantSpectrum.surface n univ ≠ ∞ := by
    rw [SecantSpectrum.surface, Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne
  have hsurf_ofReal : ENNReal.ofReal ((SecantSpectrum.surface n).real univ) =
      SecantSpectrum.surface n univ :=
    ENNReal.ofReal_toReal hsurf_ne
  have hmeas_d : Measurable (fun r : ℝ =>
      if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) else 0) := by
    have hU : Measurable (fun r : ℝ => S.U (r • S.pole)) :=
      S.regU.meas.comp (measurable_id.smul_const S.pole)
    refine Measurable.ite (measurableSet_Ioi (a := (0 : ℝ))) ?_ measurable_const
    fun_prop
  ext s hs
  rw [radMu, Measure.map_apply measurable_norm hs, S.probU_eq_withDensity,
    withDensity_apply _ (measurable_norm hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (measurable_norm hs)]
  let F : Space n → ℝ≥0∞ :=
    (norm ⁻¹' s).indicator (fun x => (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1))
  have hF_meas : Measurable F :=
    (measurable_const.mul (S.regU.meas.enorm.pow_const _)).indicator (measurable_norm hs)
  rw [lintegral_polar hF_meas]
  have hL_eq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      ∫⁻ θ : SecantSpectrum.Directions n, F (r • (θ : Space n)) ∂SecantSpectrum.surface n) =
      ∫⁻ r in s ∩ Ioi (0 : ℝ), ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) := by
    have hrad : ∀ r : ℝ, 0 < r → ∀ θ : SecantSpectrum.Directions n,
        F (r • (θ : Space n)) =
        s.indicator (fun r => (ENNReal.ofReal S.mass)⁻¹ *
          ‖S.U (r • S.pole)‖ₑ ^ (E.P + 1)) r := fun r hr θ => by
      have hθ : ‖(θ : Space n)‖ = 1 := by simp
      have hnorm : ‖r • (θ : Space n)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, hθ, mul_one]
      have hnorm_p : ‖r • S.pole‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one]
      have hUeq : S.U (r • (θ : Space n)) = S.U (r • S.pole) :=
        S.physU.2.1.1 (hnorm.trans hnorm_p.symm)
      by_cases hrs : r ∈ s
      · have hmem : r • (θ : Space n) ∈ norm ⁻¹' s := by simpa [hnorm] using hrs
        simp [F, hmem, hrs, hUeq]
      · have hnmem : r • (θ : Space n) ∉ norm ⁻¹' s := by simpa [hnorm] using hrs
        simp [F, hnmem, hrs]
    rw [← lintegral_indicator (hs.inter measurableSet_Ioi),
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · have hr_mem : r ∈ Ioi (0 : ℝ) := hr
      simp only [Set.indicator_of_mem hr_mem]
      have hconst : (∫⁻ θ : SecantSpectrum.Directions n, F (r • (θ : Space n))
          ∂SecantSpectrum.surface n) =
          s.indicator (fun r => (ENNReal.ofReal S.mass)⁻¹ *
            ‖S.U (r • S.pole)‖ₑ ^ (E.P + 1)) r * SecantSpectrum.surface n univ := by
        rw [lintegral_congr (hrad r hr), lintegral_const]
      rw [hconst]
      by_cases hrs : r ∈ s
      · simp only [Set.indicator_of_mem hrs, Set.indicator_of_mem (show r ∈ s ∩ Ioi (0 : ℝ) from ⟨hrs, hr⟩)]
        have hUr : 0 < S.U (r • S.pole) := S.regU.pos _ (by
          intro h0
          have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one, norm_zero] at this
          exact hr.ne' this)
        have hP1 : 0 < E.P + 1 := by linarith [S.ids.P_pos]
        rw [← hsurf_ofReal, Real.enorm_eq_ofReal hUr.le,
          ENNReal.ofReal_rpow_of_nonneg hUr.le hP1.le,
          ← ENNReal.ofReal_inv_of_pos S.mass_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr S.mass_pos.le),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr S.mass_pos.le) (rpow_nonneg hUr.le _)),
          ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        congr 1
        unfold cylMass
        field_simp [S.mass_pos.ne', hsurf_pos.ne']
      · have hnot : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hrs h.1
        simp [hrs, hnot]
    · have hnot1 : r ∉ Ioi (0 : ℝ) := hr
      have hnot2 : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hr h.2
      simp [hnot1, hnot2]
  rw [hL_eq]
  rw [← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  refine lintegral_congr fun r => ?_
  by_cases hrs : r ∈ s
  · by_cases hr : 0 < r
    · simp [hrs, hr]
    · have hnot : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hr h.2
      simp [hrs, hr, hnot]
  · have hnot : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hrs h.1
    simp [hrs, hnot]

lemma radNu_eq_withDensity :
    S.radNu = volume.withDensity (fun s : ℝ =>
      if 0 < s then ENNReal.ofReal (S.cylMass⁻¹ * s ^ (n - 1) *
        S.V (s • S.pole) ^ (E.Q + 1)) else 0) := by
  rw [← S.swap_radMu, S.swap.radMu_eq_withDensity, S.swap_cylMass]; rfl

lemma radMu_nullSingleton : NullSingletonClass S.radMu := by
  rw [S.radMu_eq_withDensity]
  exact ⟨fun r => withDensity_absolutelyContinuous _ _ (measure_singleton r)⟩

lemma radNu_nullSingleton : NullSingletonClass S.radNu := by
  rw [← S.swap_radMu]; exact S.swap.radMu_nullSingleton

lemma radMu_supp : ∀ᵐ r ∂S.radMu, 0 < r := by
  rw [S.radMu_eq_withDensity, ae_iff]
  have hset : {r : ℝ | ¬ 0 < r} = Iic (0 : ℝ) := by ext r; simp
  rw [hset, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic (fun r hr => ?_)
  have hrle : r ≤ 0 := hr
  simp [not_lt.mpr hrle]

lemma radNu_supp : ∀ᵐ s ∂S.radNu, 0 < s := by
  rw [← S.swap_radMu]; exact S.swap.radMu_supp

lemma radMu_full (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : 0 < S.radMu (Ioo a b) := by
  rw [S.radMu_eq_withDensity, withDensity_apply _ measurableSet_Ioo]
  have hmeas : Measurable (fun r : ℝ =>
      if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) else 0) := by
    have hU : Measurable (fun r : ℝ => S.U (r • S.pole)) :=
      S.regU.meas.comp (measurable_id.smul_const S.pole)
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    fun_prop
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff hmeas] at h0
  have hnull : volume (Ioo a b) = 0 := by
    have hfalse : ∀ᵐ r ∂volume.restrict (Ioo a b), False := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with r hr hmem
      have hr0 : 0 < r := ha.trans_lt hmem.1
      have hUr : 0 < S.U (r • S.pole) := S.regU.pos _ (by
        intro hz
        have := congrArg norm hz
        rw [norm_smul, Real.norm_of_nonneg hr0.le, S.pole_norm, mul_one, norm_zero] at this
        exact hr0.ne' this)
      have hpos : 0 < ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) * S.U (r • S.pole) ^ (E.P + 1)) :=
        ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (inv_pos.mpr S.cylMass_pos) (pow_pos hr0 _))
          (rpow_pos_of_pos hUr _))
      simp only [hr0, ↓reduceIte] at hr
      exact hpos.ne' hr
    rw [ae_iff] at hfalse
    have := hfalse
    simpa [Measure.restrict_apply_univ] using this
  exact (Real.volume_Ioo (a := a) (b := b) ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull

lemma radNu_full (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : 0 < S.radNu (Ioo a b) := by
  rw [← S.swap_radMu]; exact S.swap.radMu_full a b ha hab

def pullU : Riesz.L2 S.radMu →ₗᵢ[ℝ] Lp ℝ 2 S.probU :=
  lpCompLI norm ⟨measurable_norm, rfl⟩

def pullV : Riesz.L2 S.radNu →ₗᵢ[ℝ] Lp ℝ 2 S.probV :=
  lpCompLI norm ⟨measurable_norm, rfl⟩

lemma pullU_ae (f : Riesz.L2 S.radMu) : ∀ᵐ x ∂S.probU, S.pullU f x = f ‖x‖ :=
  Lp.coeFn_compMeasurePreserving f ⟨measurable_norm, rfl⟩

lemma pullV_ae (g : Riesz.L2 S.radNu) : ∀ᵐ y ∂S.probV, S.pullV g y = g ‖y‖ :=
  Lp.coeFn_compMeasurePreserving g ⟨measurable_norm, rfl⟩

lemma pullU_radial (f : Riesz.L2 S.radMu) : OddReflection.Radial S.reflectIso (S.pullU f) := by
  intro e _
  apply Lp.ext
  filter_upwards [S.reflectIso_ae e (S.pullU f),
    (S.mp_reflectU e).quasiMeasurePreserving.ae_eq_comp (S.pullU_ae f), S.pullU_ae f]
    with x hx1 hx2 hx3
  change (S.reflectIso e (S.pullU f)) x = (S.pullU f) x
  rw [hx1]
  have hx2' : (S.pullU f) (σ e x) = f ‖σ e x‖ := hx2
  rw [hx2', hx3, (σ e).norm_map]

/-- Every reflection-invariant `L²(S.probU)` vector lies in the range of `S.pullU`. -/
lemma ae_radial_of_radial {v : Lp ℝ 2 S.probU} (hv : OddReflection.Radial S.reflectIso v) :
    ∃ f : Riesz.L2 S.radMu, S.pullU f = v := by
  have := S.neZero
  have hv_meas : AEStronglyMeasurable (v : Space n → ℝ) volume :=
    (Lp.memLp v).1.mono_ac S.volume_ac_probU
  have hv_loc : ∀ k : ℕ, IntegrableOn (v : Space n → ℝ)
      {x : Space n | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1} volume := fun k => by
    let K : Set (Space n) := {x | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (k : ℝ) + 1}
    have hK_meas : MeasurableSet K :=
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    have hK_cpt : IsCompact K := by
      refine (isCompact_closedBall (0 : Space n) ((k : ℝ) + 1)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) (fun x hx => ?_)
      simpa [mem_closedBall_zero_iff] using hx.2
    have hK_ne : K.Nonempty := by
      refine ⟨S.pole, ?_, ?_⟩
      · rw [S.pole_norm]
        exact (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)
      · rw [S.pole_norm]; linarith
    have hU_cont : ContinuousOn S.U K := fun x hx =>
      (S.regU.cont x (norm_pos_iff.mp ((by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans_le hx.1))).continuousWithinAt
    obtain ⟨x₀, hx₀, hmin⟩ := hK_cpt.exists_isMinOn hK_ne hU_cont
    have hc : 0 < S.U x₀ := S.regU.pos x₀ (norm_pos_iff.mp
      ((by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans_le hx₀.1))
    have hP1 : 0 < E.P + 1 := by linarith [S.ids.P_pos]
    have hU_min : ∀ x ∈ K, S.U x₀ ≤ S.U x := fun x hx => hmin hx
    -- `v ∈ L²(S.probU)` → `v ∈ L¹(S.probU)` → `v ∈ L¹(K, volume)` since density ≥ `S.mass⁻¹ * c^{P+1}` on `K`
    have := S.probU_prob
    have hv_L1 : Integrable (v : Space n → ℝ) S.probU :=
      (Lp.memLp v).integrable (by norm_num)
    have hfin_prob : ∫⁻ x in K, ‖v x‖ₑ ∂S.probU < ∞ :=
      (setLIntegral_le_lintegral K _).trans_lt hv_L1.2
    refine ⟨hv_meas.restrict, ?_⟩
    rw [HasFiniteIntegral]
    let c₀ : ℝ≥0∞ := (ENNReal.ofReal S.mass)⁻¹ * ENNReal.ofReal (S.U x₀ ^ (E.P + 1))
    have hc₀_pos : 0 < c₀ :=
      ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr (rpow_pos_of_pos hc _)).ne'
    have hc₀_ne : c₀ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos).ne')
        ENNReal.ofReal_ne_top
    let vf' : Space n → ℝ := hv_meas.mk (v : Space n → ℝ)
    have hvf'_meas : Measurable vf' := hv_meas.measurable_mk
    have hvf'_ae_vol : (v : Space n → ℝ) =ᵐ[volume] vf' := hv_meas.ae_eq_mk
    have hvf'_ae_prob : (v : Space n → ℝ) =ᵐ[S.probU] vf' := S.probU_ac.ae_eq hvf'_ae_vol
    have hle : c₀ * ∫⁻ x in K, ‖vf' x‖ₑ ∂volume ≤ ∫⁻ x in K, ‖vf' x‖ₑ ∂S.probU := by
      have hd_meas : Measurable (fun x : Space n => (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1)) :=
        measurable_const.mul (S.regU.meas.enorm.pow_const _)
      rw [S.probU_eq_withDensity, setLIntegral_withDensity_eq_setLIntegral_mul _ hd_meas
        hvf'_meas.enorm hK_meas, ← lintegral_const_mul' _ _ hc₀_ne]
      refine setLIntegral_mono_ae' hK_meas (.of_forall fun x hx => ?_)
      have hUx : 0 < S.U x := hc.trans_le (hU_min x hx)
      have hpow_le : ENNReal.ofReal (S.U x₀ ^ (E.P + 1)) ≤ ‖S.U x‖ₑ ^ (E.P + 1) := by
        rw [Real.enorm_eq_ofReal hUx.le, ENNReal.ofReal_rpow_of_nonneg hUx.le hP1.le]
        exact ENNReal.ofReal_le_ofReal (rpow_le_rpow hc.le (hU_min x hx) hP1.le)
      change (ENNReal.ofReal S.mass)⁻¹ * ENNReal.ofReal (S.U x₀ ^ (E.P + 1)) * ‖vf' x‖ₑ ≤
        (ENNReal.ofReal S.mass)⁻¹ * ‖S.U x‖ₑ ^ (E.P + 1) * ‖vf' x‖ₑ
      exact mul_le_mul_left (mul_le_mul_right hpow_le _) _
    have hEqV : (∫⁻ x in K, ‖v x‖ₑ ∂volume) = ∫⁻ x in K, ‖vf' x‖ₑ ∂volume :=
      lintegral_congr_ae ((ae_restrict_of_ae hvf'_ae_vol).mono fun x hx => congrArg enorm hx)
    have hEqP : (∫⁻ x in K, ‖v x‖ₑ ∂S.probU) = ∫⁻ x in K, ‖vf' x‖ₑ ∂S.probU :=
      lintegral_congr_ae ((ae_restrict_of_ae hvf'_ae_prob).mono fun x hx => congrArg enorm hx)
    by_contra htop
    rw [not_lt, top_le_iff, hEqV] at htop
    rw [htop, ENNReal.mul_top hc₀_pos.ne', ← hEqP] at hle
    exact lt_irrefl ∞ (hle.trans_lt hfin_prob)
  have hv_inv : ∀ e : Space n, e ≠ 0 → (fun x => v (σ e x)) =ᵐ[volume] v := fun e he => by
    refine S.volume_ac_probU.ae_eq ?_
    have h1 := S.reflectIso_ae e v
    rw [hv e he] at h1
    exact h1.mono fun x hx => hx.symm
  obtain ⟨g, hg_meas, hg_ae⟩ := exists_radial_ae_of_reflect_inv S.pole_norm hv_meas hv_loc hv_inv
  have hg_probU : (v : Space n → ℝ) =ᵐ[S.probU] (g ∘ norm) := S.probU_ac.ae_eq hg_ae
  have hg_mem : MemLp g 2 S.radMu := by
    rw [radMu, memLp_map_measure_iff hg_meas.aestronglyMeasurable measurable_norm.aemeasurable]
    exact (Lp.memLp v).ae_eq hg_probU
  refine ⟨hg_mem.toLp g, ?_⟩
  apply Lp.ext
  have hcomp : (fun x => (hg_mem.toLp g) ‖x‖) =ᵐ[S.probU] (g ∘ norm) :=
    (⟨measurable_norm, rfl⟩ : MeasurePreserving norm S.probU S.radMu).quasiMeasurePreserving.ae_eq_comp
      hg_mem.coeFn_toLp
  filter_upwards [S.pullU_ae (hg_mem.toLp g), hcomp, hg_probU] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

/-! ### Radial kernel `radKernel`, `Hardy.Law`, `radOp`, intertwining, and universal compactness -/

def radKernel (r s : ℝ) : ℝ :=
  if r ≤ 0 ∨ s ≤ 0 then 0
  else S.cylMass * (SecantSpectrum.haarKernel S.pole S.l).K r s / (S.Xray r * S.Yray s)

lemma radKernel_swap (r s : ℝ) :
    S.swap.radKernel s r = S.radKernel r s := by
  unfold radKernel
  by_cases h : r ≤ 0 ∨ s ≤ 0
  · have h' : s ≤ 0 ∨ r ≤ 0 := h.symm
    simp [h, h']
  · have h' : ¬(s ≤ 0 ∨ r ≤ 0) := fun hc => h hc.symm
    simp only [h, h', ↓reduceIte]
    rw [S.swap_cylMass]
    have hsym := SecantSpectrum.haar_symm S.pole_norm S.l s r
    change S.cylMass * (SecantSpectrum.haarKernel S.pole S.l).K s r / (S.Yray s * S.Xray r) = _
    rw [hsym, mul_comm (S.Yray s) (S.Xray r)]

lemma radKernel_meas : Measurable (Function.uncurry S.radKernel) := by
  have hK := SecantSpectrum.haar_measurable S.pole S.l
  have hX : Measurable S.Xray := by
    have hX0 : Measurable (MovingPlanes.X S.l E.γ E.Q S.V) := by
      have h1 : ∀ x : Space n, x ≠ 0 → MovingPlanes.X S.l E.γ E.Q S.V x =
          ‖x‖ ^ E.β * S.U x := fun x hx => by
        have hrow := S.rowU x hx
        rw [hrow, ← mul_assoc, ← rpow_add (norm_pos_iff.mpr hx), add_neg_cancel, rpow_zero, one_mul]
        rfl
      have hm1 : Measurable (fun x : Space n => if x = 0 then MovingPlanes.X S.l E.γ E.Q S.V 0
          else ‖x‖ ^ E.β * S.U x) := by
        have hU := S.regU.meas
        refine Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      have heq : (fun x : Space n => if x = 0 then MovingPlanes.X S.l E.γ E.Q S.V 0
          else ‖x‖ ^ E.β * S.U x) = MovingPlanes.X S.l E.γ E.Q S.V := by
        funext x
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, h1 x hx]
      exact heq ▸ hm1
    exact hX0.comp (measurable_id.smul_const S.pole)
  have hY : Measurable S.Yray := by
    have hY0 : Measurable (MovingPlanes.X S.l E.β E.P S.U) := by
      have h1 : ∀ y : Space n, y ≠ 0 → MovingPlanes.X S.l E.β E.P S.U y =
          ‖y‖ ^ E.γ * S.V y := fun y hy => by
        have hrow := S.rowV y hy
        rw [hrow, ← mul_assoc, ← rpow_add (norm_pos_iff.mpr hy), add_neg_cancel, rpow_zero, one_mul]
        rfl
      have hm1 : Measurable (fun y : Space n => if y = 0 then MovingPlanes.X S.l E.β E.P S.U 0
          else ‖y‖ ^ E.γ * S.V y) := by
        have hV := S.regV.meas
        refine Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      have heq : (fun y : Space n => if y = 0 then MovingPlanes.X S.l E.β E.P S.U 0
          else ‖y‖ ^ E.γ * S.V y) = MovingPlanes.X S.l E.β E.P S.U := by
        funext y
        by_cases hy : y = 0
        · simp [hy]
        · simp [hy, h1 y hy]
      exact heq ▸ hm1
    exact hY0.comp (measurable_id.smul_const S.pole)
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_Iic.preimage measurable_fst).union (measurableSet_Iic.preimage measurable_snd)
  unfold Function.uncurry radKernel
  refine Measurable.ite hset measurable_const ?_
  fun_prop

lemma Xray_eq_rpow_U {r : ℝ} (hr : 0 < r) : S.Xray r = r ^ E.β * S.U (r • S.pole) := by
  have hx : r • S.pole ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one, norm_zero] at this
    exact hr.ne' this
  have hnorm : ‖r • S.pole‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one]
  unfold Xray MovingPlanes.ray
  have hrow := S.rowU (r • S.pole) hx
  rw [hnorm] at hrow
  rw [hrow, ← mul_assoc, ← rpow_add hr, add_neg_cancel, rpow_zero, one_mul]
  rfl

lemma Yray_eq_rpow_V {s : ℝ} (hs : 0 < s) : S.Yray s = s ^ E.γ * S.V (s • S.pole) :=
  S.swap.Xray_eq_rpow_U hs

lemma Xray_pos {r : ℝ} (hr : 0 < r) : 0 < S.Xray r := by
  rw [S.Xray_eq_rpow_U hr]
  have hx : r • S.pole ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one, norm_zero] at this
    exact hr.ne' this
  exact mul_pos (rpow_pos_of_pos hr _) (S.regU.pos _ hx)

lemma Yray_pos {s : ℝ} (hs : 0 < s) : 0 < S.Yray s := S.swap.Xray_pos hs

lemma radKernel_nonneg (r s : ℝ) : 0 ≤ S.radKernel r s := by
  unfold radKernel
  split_ifs with h
  · exact le_rfl
  · push Not at h
    refine div_nonneg (mul_nonneg S.cylMass_pos.le ?_)
      (mul_pos (S.Xray_pos h.1) (S.Yray_pos h.2)).le
    exact integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _

/-- Polar reduction of the full-space kernel integral against a radial function `f ‖y‖`. -/
lemma fullKernel_integral_radial {x : Space n} (hx : x ≠ 0) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f S.radNu)
    (hf_int : Integrable (fun y => S.fullKernel x y * f ‖y‖) S.probV) :
    Integrable (fun s => S.radKernel ‖x‖ s * f s) S.radNu ∧
    (∫ y, S.fullKernel x y * f ‖y‖ ∂S.probV) = ∫ s, S.radKernel ‖x‖ s * f s ∂S.radNu := by
  have := S.neZero
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hQ : 0 < E.Q := S.ids.Q_pos
  have hXeq : MovingPlanes.X S.l E.γ E.Q S.V x = S.Xray ‖x‖ := by
    have hnorm : ‖x‖ = ‖‖x‖ • S.pole‖ := by simp [norm_smul, S.pole_norm]
    exact S.physU.2.2.1.1 hnorm
  have hXpos : 0 < S.Xray ‖x‖ := S.Xray_pos hr
  let f' : ℝ → ℝ := hf_meas.mk f
  have hf'_meas : Measurable f' := hf_meas.measurable_mk
  have hf'_ae : f =ᵐ[S.radNu] f' := hf_meas.ae_eq_mk
  have hf'_probV : (fun y : Space n => f ‖y‖) =ᵐ[S.probV] (fun y : Space n => f' ‖y‖) :=
    (⟨measurable_norm, rfl⟩ : MeasurePreserving norm S.probV S.radNu).quasiMeasurePreserving.ae_eq_comp hf'_ae
  have hf'_int : Integrable (fun y => S.fullKernel x y * f' ‖y‖) S.probV :=
    hf_int.congr (hf'_probV.mono fun y hy => by
      have hy' : f ‖y‖ = f' ‖y‖ := hy
      dsimp only; rw [hy'])
  -- Rewrite the `S.probV` integrability as `volume` integrability of `F y = riesz l x y * source γ Q V y * f' ‖y‖`
  let F : Space n → ℝ := fun y => riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y * f' ‖y‖
  have hF_int : Integrable F volume := by
    have hd_meas : Measurable (fun y : Space n => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) :=
      measurable_const.mul (S.regV.meas.enorm.pow_const _)
    rw [S.probV_eq_withDensity] at hf'_int
    have h1 := (integrable_withDensity_iff_integrable_smul₀' hd_meas.aemeasurable
      (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) enorm_ne_top))).mp hf'_int
    refine (h1.const_mul (S.Xray ‖x‖)).congr ?_
    filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy
    have hVy : 0 < S.V y := S.regV.pos y hy
    have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)).toReal =
        S.mass⁻¹ * S.V y ^ (E.Q + 1) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
        ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVy.le, ENNReal.toReal_ofReal hVy.le]
    rw [smul_eq_mul, hden]
    unfold F fullKernel MovingPlanes.conditionalKernel MovingPlanes.source
    have hrowU : S.U x = ‖x‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V x := S.rowU x hx
    rw [hrowU, hXeq, rpow_add_one hVy.ne']
    have hnx : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos hr _
    field_simp [S.mass_pos.ne', hXpos.ne', hVy.ne', hnx.ne']
  have hF_meas : Measurable F := by
    have hV := S.regV.meas
    unfold F MovingPlanes.source riesz
    fun_prop
  have hpolar_val : ∀ s : ℝ, 0 < s →
      (∫ θ : SecantSpectrum.Directions n, F (s • (θ : Space n)) ∂SecantSpectrum.surface n) =
        (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s *
          (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * f' s) := fun s hs => by
    have hpull : ∀ θ : SecantSpectrum.Directions n,
        F (s • (θ : Space n)) =
          riesz S.l x (s • (θ : Space n)) * (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * f' s) := fun θ => by
      have hθ : ‖(θ : Space n)‖ = 1 := by simp
      have hn1 : ‖s • (θ : Space n)‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hθ, mul_one]
      have hn2 : ‖s • S.pole‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, S.pole_norm, mul_one]
      have hVeq : S.V (s • (θ : Space n)) = S.V (s • S.pole) := S.physV.2.1.1 (hn1.trans hn2.symm)
      simp only [F, MovingPlanes.source, hn1, hVeq]; ring
    simp_rw [hpull]
    rw [integral_mul_const, spherical_riesz_eq_haar S.pole_norm S.l x s]
  -- Integrability on `S.radNu` via `lintegral_polar` on `‖F‖ₑ`
  have hdens_meas : Measurable (fun s : ℝ =>
      if 0 < s then ENNReal.ofReal (S.cylMass⁻¹ * s ^ (n - 1) *
        S.V (s • S.pole) ^ (E.Q + 1)) else 0) := by
    have hV : Measurable (fun s : ℝ => S.V (s • S.pole)) :=
      S.regV.meas.comp (measurable_id.smul_const S.pole)
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    fun_prop
  have hrad'_int : Integrable (fun s => S.radKernel ‖x‖ s * f' s) S.radNu := by
    have hK_meas : Measurable (fun s => S.radKernel ‖x‖ s * f' s) :=
      (S.radKernel_meas.comp (measurable_const.prodMk measurable_id)).mul hf'_meas
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, S.radNu_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hdens_meas hK_meas.enorm]
    have hfin_F : (∫⁻ y : Space n, ‖F y‖ₑ) < ∞ := hF_int.2
    rw [lintegral_polar hF_meas.enorm] at hfin_F
    have hle : (∫⁻ s, (if 0 < s then ENNReal.ofReal (S.cylMass⁻¹ * s ^ (n - 1) *
        S.V (s • S.pole) ^ (E.Q + 1)) else 0) * ‖S.radKernel ‖x‖ s * f' s‖ₑ) ≤
        ENNReal.ofReal (S.Xray ‖x‖)⁻¹ * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (n - 1)) *
          ∫⁻ θ : SecantSpectrum.Directions n, ‖F (s • (θ : Space n))‖ₑ ∂SecantSpectrum.surface n := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_mono fun s => ?_
      by_cases hs : 0 < s
      · have hs_mem : s ∈ Ioi (0 : ℝ) := hs
        simp only [hs, ↓reduceIte, Set.indicator_of_mem hs_mem]
        have hVs : 0 < S.V (s • S.pole) := S.regV.pos _ (by
          intro hz; have := congrArg norm hz
          rw [norm_smul, Real.norm_of_nonneg hs.le, S.pole_norm, mul_one, norm_zero] at this
          exact hs.ne' this)
        have hrad_eq : S.radKernel ‖x‖ s =
            S.cylMass * (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s / (S.Xray ‖x‖ * S.Yray s) := by
          unfold radKernel; simp [not_le.mpr hr, not_le.mpr hs]
        have hnnK : 0 ≤ (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s :=
          integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
        have hK_lint : ENNReal.ofReal ((SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s) ≤
            ∫⁻ θ : SecantSpectrum.Directions n, ‖riesz S.l x (s • (θ : Space n))‖ₑ
              ∂SecantSpectrum.surface n := by
          rw [← spherical_riesz_eq_haar S.pole_norm S.l x s, ← Real.enorm_eq_ofReal (by
            rw [spherical_riesz_eq_haar S.pole_norm S.l x s]; exact hnnK)]
          exact enorm_integral_le_lintegral_enorm _
        have hF_pull : ∀ θ : SecantSpectrum.Directions n,
            ‖F (s • (θ : Space n))‖ₑ =
              ‖riesz S.l x (s • (θ : Space n))‖ₑ *
                ENNReal.ofReal (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * |f' s|) := fun θ => by
          have hθ : ‖(θ : Space n)‖ = 1 := by simp
          have hn1 : ‖s • (θ : Space n)‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, hθ, mul_one]
          have hn2 : ‖s • S.pole‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, S.pole_norm, mul_one]
          have hVeq : S.V (s • (θ : Space n)) = S.V (s • S.pole) := S.physV.2.1.1 (hn1.trans hn2.symm)
          have hFeq : F (s • (θ : Space n)) =
              riesz S.l x (s • (θ : Space n)) * (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * f' s) := by
            simp only [F, MovingPlanes.source, hn1, hVeq]; ring
          rw [hFeq, enorm_mul, Real.enorm_eq_ofReal_abs (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * f' s),
            abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hs _), abs_of_pos (rpow_pos_of_pos hVs _)]
        simp_rw [hF_pull]
        rw [lintegral_mul_const _ (by unfold riesz; fun_prop)]
        -- Compare the prefactors explicitly
        have hnn1 : 0 ≤ S.cylMass⁻¹ * s ^ (n - 1) * S.V (s • S.pole) ^ (E.Q + 1) :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr S.cylMass_pos.le) (pow_nonneg hs.le _))
            (rpow_nonneg hVs.le _)
        have hnn2 : 0 ≤ S.cylMass * (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s /
            (S.Xray ‖x‖ * S.Yray s) :=
          div_nonneg (mul_nonneg S.cylMass_pos.le hnnK) (mul_pos hXpos (S.Yray_pos hs)).le
        have hnn3 : 0 ≤ (S.Xray ‖x‖)⁻¹ * s ^ (n - 1) :=
          mul_nonneg (inv_nonneg.mpr hXpos.le) (pow_nonneg hs.le _)
        have hnn4 : 0 ≤ (S.Xray ‖x‖)⁻¹ * s ^ (n - 1) *
            (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s :=
          mul_nonneg hnn3 hnnK
        have hL_simpl : ENNReal.ofReal (S.cylMass⁻¹ * s ^ (n - 1) * S.V (s • S.pole) ^ (E.Q + 1)) *
            ‖S.radKernel ‖x‖ s * f' s‖ₑ =
            ENNReal.ofReal (S.Xray ‖x‖)⁻¹ * ENNReal.ofReal (s ^ (n - 1)) *
              ENNReal.ofReal ((SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s) *
              ENNReal.ofReal (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * |f' s|) := by
          rw [hrad_eq, enorm_mul, Real.enorm_eq_ofReal_abs (f' s), Real.enorm_eq_ofReal hnn2]
          rw [← ENNReal.ofReal_mul hnn2, ← ENNReal.ofReal_mul hnn1,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hXpos.le), ← ENNReal.ofReal_mul hnn3,
            ← ENNReal.ofReal_mul hnn4]
          congr 1
          rw [S.Yray_eq_rpow_V hs, rpow_add_one hVs.ne', rpow_neg hs.le]
          field_simp [S.cylMass_pos.ne', hXpos.ne', hVs.ne', (rpow_pos_of_pos hs E.γ).ne']
        calc ENNReal.ofReal (S.cylMass⁻¹ * s ^ (n - 1) * S.V (s • S.pole) ^ (E.Q + 1)) *
              ‖S.radKernel ‖x‖ s * f' s‖ₑ
            = ENNReal.ofReal (S.Xray ‖x‖)⁻¹ * (ENNReal.ofReal (s ^ (n - 1)) *
                (ENNReal.ofReal ((SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s) *
                  ENNReal.ofReal (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * |f' s|))) := by
              rw [hL_simpl]; ring
          _ ≤ ENNReal.ofReal (S.Xray ‖x‖)⁻¹ * (ENNReal.ofReal (s ^ (n - 1)) *
                ((∫⁻ θ : SecantSpectrum.Directions n, ‖riesz S.l x (s • (θ : Space n))‖ₑ
                    ∂SecantSpectrum.surface n) *
                  ENNReal.ofReal (s ^ (-E.γ) * S.V (s • S.pole) ^ E.Q * |f' s|))) :=
              mul_le_mul_right (mul_le_mul_right (mul_le_mul_left hK_lint _) _) _
      · have hs_nmem : s ∉ Ioi (0 : ℝ) := hs
        simp [hs, hs_nmem]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_F)
  have hrad_int : Integrable (fun s => S.radKernel ‖x‖ s * f s) S.radNu :=
    hrad'_int.congr (hf'_ae.symm.mono fun s hs => by dsimp only; rw [hs])
  refine ⟨hrad_int, ?_⟩
  have hL_eq : (∫ y, S.fullKernel x y * f ‖y‖ ∂S.probV) =
      ∫ y, S.fullKernel x y * f' ‖y‖ ∂S.probV :=
    integral_congr_ae (hf'_probV.mono fun y hy => by
      have hy' : f ‖y‖ = f' ‖y‖ := hy; dsimp only; rw [hy'])
  have hR_eq : (∫ s, S.radKernel ‖x‖ s * f s ∂S.radNu) =
      ∫ s, S.radKernel ‖x‖ s * f' s ∂S.radNu :=
    integral_congr_ae (hf'_ae.mono fun s hs => by dsimp only; rw [hs])
  rw [hL_eq, hR_eq]
  rw [S.fullKernel_integral_row hx (fun y => f' ‖y‖), hXeq, integral_polar hF_int,
    ← integral_const_mul, S.radNu_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul hdens_meas (.of_forall fun s => by
      split_ifs <;> [exact ENNReal.ofReal_lt_top; exact ENNReal.zero_lt_top])]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases hs : 0 < s
  · have hs_mem : s ∈ Ioi (0 : ℝ) := hs
    have hVs : 0 < S.V (s • S.pole) := S.regV.pos _ (by
      intro hz; have := congrArg norm hz
      rw [norm_smul, Real.norm_of_nonneg hs.le, S.pole_norm, mul_one, norm_zero] at this
      exact hs.ne' this)
    simp only [Set.indicator_of_mem hs_mem, hs, ↓reduceIte, smul_eq_mul,
      ENNReal.toReal_ofReal (show 0 ≤ S.cylMass⁻¹ * s ^ (n - 1) * S.V (s • S.pole) ^ (E.Q + 1) by
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr S.cylMass_pos.le) (pow_nonneg hs.le _))
          (rpow_nonneg hVs.le _))]
    rw [hpolar_val s hs]
    have hrad_eq : S.radKernel ‖x‖ s =
        S.cylMass * (SecantSpectrum.haarKernel S.pole S.l).K ‖x‖ s / (S.Xray ‖x‖ * S.Yray s) := by
      unfold radKernel; simp [not_le.mpr hr, not_le.mpr hs]
    rw [hrad_eq, S.Yray_eq_rpow_V hs, rpow_add_one hVs.ne', rpow_neg hs.le]
    field_simp [S.cylMass_pos.ne', hXpos.ne', hVs.ne', (rpow_pos_of_pos hs E.γ).ne']
  · have hs_nmem : s ∉ Ioi (0 : ℝ) := hs
    simp [hs, hs_nmem]

lemma radKernel_row {r : ℝ} (hr : 0 < r) :
    Integrable (S.radKernel r) S.radNu ∧ (∫ s, S.radKernel r s ∂S.radNu) = 1 := by
  let x : Space n := r • S.pole
  have hnorm : ‖x‖ = r := by simp [x, norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm]
  have hx : x ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hr)
  have hrow := S.fullKernel_row hx
  have hrad := S.fullKernel_integral_radial hx
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (1 : ℝ)) S.radNu)
    (by simpa using hrow.1)
  simp only [mul_one, hnorm] at hrad
  exact ⟨hrad.1, hrad.2.symm.trans hrow.2.1⟩

lemma radKernel_col {s : ℝ} (hs : 0 < s) :
    Integrable (Function.swap S.radKernel s) S.radMu ∧
      (∫ r, Function.swap S.radKernel s r ∂S.radMu) = 1 := by
  have h := S.swap.radKernel_row hs
  rw [S.swap_radNu] at h
  have hswap : S.swap.radKernel s = Function.swap S.radKernel s :=
    funext fun r => S.radKernel_swap r s
  rwa [hswap] at h

lemma radLaw : Hardy.Law S.radMu S.radNu S.radKernel where
  joint := by
    have := S.radMu_prob
    have := S.radNu_prob
    refine ⟨S.radKernel_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ S.radKernel_meas.enorm.aemeasurable]
    have hrow : ∀ᵐ r ∂S.radMu, ∫⁻ s, ‖S.radKernel r s‖ₑ ∂S.radNu = 1 := by
      filter_upwards [S.radMu_supp] with r hr
      have h := S.radKernel_row hr
      have hof := ofReal_integral_eq_lintegral_ofReal h.1 (.of_forall (S.radKernel_nonneg r))
      rw [h.2, ENNReal.ofReal_one] at hof
      rw [hof]
      exact lintegral_congr fun s => Real.enorm_eq_ofReal (S.radKernel_nonneg r s)
    change (∫⁻ r, ∫⁻ s, ‖S.radKernel r s‖ₑ ∂S.radNu ∂S.radMu) < ∞
    rw [lintegral_congr_ae hrow, lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_lt_top
  row := S.radMu_supp.mono fun _ hr => S.radKernel_row hr
  col := S.radNu_supp.mono fun _ hs => S.radKernel_col hs

def radOp : Riesz.L2 S.radNu →L[ℝ] Riesz.L2 S.radMu :=
  have := S.radMu_prob
  have := S.radNu_prob
  Compactness.condOp S.radLaw S.radKernel_meas (.of_forall fun r => .of_forall (S.radKernel_nonneg r))

lemma radOp_represents : Riesz.Represents S.radOp S.radKernel :=
  have := S.radMu_prob
  have := S.radNu_prob
  Compactness.condOp_represents S.radLaw S.radKernel_meas
    (.of_forall fun r => .of_forall (S.radKernel_nonneg r))

lemma radOp_adj_represents : Riesz.Represents (S.radOp†) (Function.swap S.radKernel) := by
  have := S.radMu_prob
  have := S.radNu_prob
  exact schurOp_adjoint_representsGen S.radKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Compactness.law_row_enorm S.radLaw (.of_forall fun r => .of_forall (S.radKernel_nonneg r)))
    (Compactness.law_col_enorm S.radLaw S.radKernel_meas
      (.of_forall fun r => .of_forall (S.radKernel_nonneg r)))

lemma pullU_radOp (f : Riesz.L2 S.radNu) :
    S.pullU (S.radOp f) = S.fullOp (S.pullV f) := by
  have := S.probU_nullSingleton
  apply Lp.ext
  have h1 := S.pullU_ae (S.radOp f)
  have h2 := (⟨measurable_norm, rfl⟩ : MeasurePreserving norm S.probU S.radMu).quasiMeasurePreserving.ae_eq_comp
    ((S.radOp_represents f).mono fun r hr => hr.2)
  have h3 := S.fullOp_represents (S.pullV f)
  filter_upwards [h1, h2, h3, S.probU.ae_ne 0] with x hx1 hx2 hx3 hx0
  have hx2' : (S.radOp f) ‖x‖ = ∫ y, S.radKernel ‖x‖ y * f y ∂S.radNu := hx2
  rw [hx1, hx2', hx3.2]
  have hf_int : Integrable (fun y => S.fullKernel x y * f ‖y‖) S.probV :=
    hx3.1.congr ((S.pullV_ae f).mono fun y hy => by dsimp only; rw [hy])
  have hpol := (S.fullKernel_integral_radial hx0 (Lp.memLp f).1 hf_int).2
  rw [← hpol]
  exact integral_congr_ae ((S.pullV_ae f).mono fun y hy => by dsimp only; rw [← hy])

lemma pullV_radOp_adj (g : Riesz.L2 S.radMu) :
    S.pullV ((S.radOp†) g) = (S.fullOp†) (S.pullU g) := by
  have := S.probV_nullSingleton
  apply Lp.ext
  have h1 := S.pullV_ae ((S.radOp†) g)
  have h2 := (⟨measurable_norm, rfl⟩ : MeasurePreserving norm S.probV S.radNu).quasiMeasurePreserving.ae_eq_comp
    ((S.radOp_adj_represents g).mono fun s hs => hs.2)
  have h3 := S.fullOp_adj_represents (S.pullU g)
  filter_upwards [h1, h2, h3, S.probV.ae_ne 0] with y hy1 hy2 hy3 hy0
  have hy2' : ((S.radOp†) g) ‖y‖ = ∫ r, Function.swap S.radKernel ‖y‖ r * g r ∂S.radMu := hy2
  rw [hy1, hy2', hy3.2]
  -- Apply `S.swap.fullKernel_integral_radial`
  have hg_meas : AEStronglyMeasurable (g : ℝ → ℝ) S.swap.radNu := by
    rw [S.swap_radNu]; exact (Lp.memLp g).1
  have hg_int : Integrable (fun x => S.swap.fullKernel y x * g ‖x‖) S.swap.probV := by
    rw [S.swap_probV]
    refine hy3.1.congr ?_
    filter_upwards [S.pullU_ae g] with x hx
    dsimp only [Function.swap]
    rw [S.fullKernel_swap, hx]
  have hpol := (S.swap.fullKernel_integral_radial hy0 hg_meas hg_int).2
  rw [S.swap_probV, S.swap_radNu] at hpol
  have hL : (∫ x, S.swap.fullKernel y x * g ‖x‖ ∂S.probU) =
      ∫ x, Function.swap S.fullKernel y x * S.pullU g x ∂S.probU :=
    integral_congr_ae ((S.pullU_ae g).mono fun x hx => by
      dsimp only [Function.swap]; rw [S.fullKernel_swap, ← hx])
  have hR : (∫ r, S.swap.radKernel ‖y‖ r * g r ∂S.radMu) =
      ∫ r, Function.swap S.radKernel ‖y‖ r * g r ∂S.radMu :=
    integral_congr_ae (.of_forall fun r => by dsimp only [Function.swap]; rw [S.radKernel_swap])
  rw [← hR, ← hpol, hL]

/-- Hypercontractive `L² → L^q` (`q > 2`) gain for `S.radOp` whenever `E.r ≤ 2`. -/
lemma radOp_compact_of_r_le_two (hr : E.r ≤ 2) : IsCompactOperator S.radOp := by
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have := S.radMu_prob
  have := S.radNu_prob
  have := S.finite_engU
  have := S.finite_engV
  obtain ⟨hq2, M, hM_ne, hgain⟩ := MovingPlanes.gain_for_cuts E hr S.regU S.regV S.rowU S.memU S.memV
  let q : ℝ := (E.P + 1) * (2 / E.r)
  have hq0 : 0 < q := by linarith
  -- Construct the rescaled full-space operator on `(S.engU, S.engV)` representing `cutKernel univ univ`
  have hKcut_eq : ∀ x y : Space n,
      MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y = S.mass⁻¹ * S.fullKernel x y := by
    intro x y
    unfold MovingPlanes.cutKernel fullKernel
    simp only [univ_prod_univ, indicator_univ, Function.uncurry_apply_pair]
    field_simp [S.mass_pos.ne']
  have hT_meas : AEStronglyMeasurable
      (Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ))
      (S.engU.prod S.engV) := by
    have h1 : Function.uncurry (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) =
        fun p => S.mass⁻¹ * Function.uncurry S.fullKernel p := by
      funext p; exact hKcut_eq p.1 p.2
    rw [h1]
    exact (S.fullKernel_meas.const_mul _).aestronglyMeasurable
  have hengU_eq : S.engU = ENNReal.ofReal S.mass • S.probU := by
    rw [probU, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hengV_eq : S.engV = ENNReal.ofReal S.mass • S.probV := by
    rw [probV, smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hm_ne0 : ENNReal.ofReal S.mass ≠ 0 := (ENNReal.ofReal_pos.mpr S.mass_pos).ne'
  have hacU_le : S.engU ≪ S.probU := by rw [hengU_eq]; exact Measure.smul_absolutelyContinuous
  have hacU_ge : S.probU ≪ S.engU := by rw [hengU_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hacV_le : S.engV ≪ S.probV := by rw [hengV_eq]; exact Measure.smul_absolutelyContinuous
  have hacV_ge : S.probV ≪ S.engV := by rw [hengV_eq]; exact Measure.absolutelyContinuous_smul hm_ne0
  have hrow_eng : ∀ᵐ x ∂S.engU,
      ∫⁻ y, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engV ≤ 1 := by
    refine hacU_le.ae_le (S.fullKernel_row_enorm.mono fun x hx => ?_)
    rw [hengV_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hx
  have hcol_eng : ∀ᵐ y ∂S.engV,
      ∫⁻ x, ‖MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y‖ₑ ∂S.engU ≤ 1 := by
    refine hacV_le.ae_le (S.fullKernel_col_enorm.mono fun y hy => ?_)
    rw [hengU_eq, lintegral_smul_measure]
    simp_rw [hKcut_eq, enorm_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr S.mass_pos.le),
      ENNReal.ofReal_inv_of_pos S.mass_pos]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm_ne0), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact hy
  let Teng : Lp ℝ 2 S.engV →L[ℝ] Lp ℝ 2 S.engU :=
    Compactness.schurOp hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  have hTeng_repr : Compactness.RepresentsGen Teng
      (MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ) :=
    Compactness.schurOp_representsGen hT_meas ENNReal.one_ne_top ENNReal.one_ne_top hrow_eng hcol_eng
  let M' : ℝ≥0∞ :=
    (ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ) - 1 / q) * M
  have hM'_ne : M' ≠ ∞ := by
    refine ENNReal.mul_ne_top ?_ hM_ne
    exact ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq2.le)) ENNReal.ofReal_ne_top
  refine Compactness.condOp_compact_of_hypercontractive S.radLaw S.radKernel_meas
    (.of_forall fun r => .of_forall (S.radKernel_nonneg r)) hq2 hM'_ne (fun f => ?_)
  -- Relate `eLpNorm (S.radOp f) (ofReal q) S.radMu` to `Teng` applied to `S.pullV f`
  have hpullV_mem : MemLp (S.pullV f : Space n → ℝ) 2 S.engV := by
    rw [hengV_eq]
    exact (Lp.memLp (S.pullV f)).smul_measure ENNReal.ofReal_ne_top
  let g_eng : Lp ℝ 2 S.engV := hpullV_mem.toLp (S.pullV f)
  let g_fn : Space n → ℝ := g_eng
  let t_fn : Space n → ℝ := Teng g_eng
  have hg_ae : g_fn =ᵐ[S.probV] (S.pullV f : Space n → ℝ) :=
    hacV_ge.ae_eq hpullV_mem.coeFn_toLp
  have hTeng_eq_full : t_fn =ᵐ[S.probU] (S.fullOp (S.pullV f) : Space n → ℝ) := by
    have h1 := hacU_ge.ae_le (hTeng_repr g_eng)
    filter_upwards [h1, S.fullOp_represents (S.pullV f)] with x hx1 hx2
    have hx1' : t_fn x = ∫ y, MovingPlanes.cutKernel S.l E.β E.γ S.U S.V univ univ x y * g_fn y ∂S.engV := hx1.2
    rw [hx1', hx2.2, hengV_eq, integral_smul_measure, ENNReal.toReal_ofReal S.mass_pos.le,
      ← integral_smul]
    refine integral_congr_ae (hg_ae.mono fun y hy => ?_)
    dsimp only
    rw [hy, hKcut_eq, smul_eq_mul]
    field_simp [S.mass_pos.ne']
  have hgain_g : eLpNorm t_fn (ENNReal.ofReal q) S.engU ≤ M * eLpNorm g_fn 2 S.engV :=
    hgain univ univ MeasurableSet.univ MeasurableSet.univ Teng hTeng_repr g_eng
  rw [hengU_eq, hengV_eq,
    eLpNorm_smul_measure_of_ne_zero hm_ne0,
    eLpNorm_smul_measure_of_ne_zero hm_ne0] at hgain_g
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofNat] at hgain_g
  have heL : eLpNorm (S.radOp f) (ENNReal.ofReal q) S.radMu =
      eLpNorm t_fn (ENNReal.ofReal q) S.probU := by
    have hmp : MeasurePreserving norm S.probU S.radMu := ⟨measurable_norm, rfl⟩
    have hae : (S.pullU (S.radOp f) : Space n → ℝ) =ᵐ[S.probU] (S.radOp f : ℝ → ℝ) ∘ norm :=
      S.pullU_ae (S.radOp f)
    rw [← eLpNorm_comp_measurePreserving (Lp.memLp (S.radOp f)).1 hmp,
      ← eLpNorm_congr_ae hae, S.pullU_radOp f,
      eLpNorm_congr_ae hTeng_eq_full.symm]
  have heR : eLpNorm g_fn 2 S.probV = eLpNorm f 2 S.radNu := by
    have hmp : MeasurePreserving norm S.probV S.radNu := ⟨measurable_norm, rfl⟩
    have hae : (S.pullV f : Space n → ℝ) =ᵐ[S.probV] (f : ℝ → ℝ) ∘ norm := S.pullV_ae f
    rw [eLpNorm_congr_ae hg_ae, eLpNorm_congr_ae hae,
      eLpNorm_comp_measurePreserving (Lp.memLp f).1 hmp]
  change eLpNorm (S.radOp f) (ENNReal.ofReal q) S.radMu ≤ M' * eLpNorm f 2 S.radNu
  rw [heL, ← heR]
  calc eLpNorm t_fn (ENNReal.ofReal q) S.probU
      = (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          ((ENNReal.ofReal S.mass) ^ (1 / q) * eLpNorm t_fn (ENNReal.ofReal q) S.probU) := by
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top,
          neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ ≤ (ENNReal.ofReal S.mass) ^ (-(1 / q)) *
          (M * ((ENNReal.ofReal S.mass) ^ (1 / (2 : ℝ)) * eLpNorm g_fn 2 S.probV)) :=
        mul_le_mul_right hgain_g _
    _ = M' * eLpNorm g_fn 2 S.probV := by
        dsimp only [M']
        rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hm_ne0 ENNReal.ofReal_ne_top]
        ring

/-- Universal compactness of `S.radOp` for ALL `0 < E.α < n` and ALL critical exponents `E`. -/
lemma radOp_compact : IsCompactOperator S.radOp := by
  rcases min_lt_iff.mp S.ids.below_two with hp | hr
  · have hswap_cpt : IsCompactOperator S.swap.radOp := S.swap.radOp_compact_of_r_le_two hp.le
    have hmpU' : MeasurePreserving (id : ℝ → ℝ) S.swap.radNu S.radMu :=
      ⟨measurable_id, by simp [S.swap_radNu]⟩
    have hmpV' : MeasurePreserving (id : ℝ → ℝ) S.radNu S.swap.radMu :=
      ⟨measurable_id, by simp [S.swap_radMu]⟩
    let iU' : Riesz.L2 S.radMu →L[ℝ] Riesz.L2 S.swap.radNu :=
      (lpCompLI id hmpU').toContinuousLinearMap
    let iV' : Riesz.L2 S.swap.radMu →L[ℝ] Riesz.L2 S.radNu :=
      (lpCompLI id hmpV').toContinuousLinearMap
    have hadj_eq : (S.radOp†) = iV'.comp (S.swap.radOp.comp iU') := by
      ext f : 1
      apply Lp.ext
      have h1 := S.radOp_adj_represents f
      have h2 := Lp.coeFn_compMeasurePreserving (S.swap.radOp (iU' f)) hmpV'
      have h3 := hmpV'.quasiMeasurePreserving.ae_eq_comp
        ((S.swap.radOp_represents (iU' f)).mono fun s hs => hs.2)
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      change ((S.radOp†) f) s = (iV' (S.swap.radOp (iU' f))) s
      have hs2' : (iV' (S.swap.radOp (iU' f))) s = (S.swap.radOp (iU' f)) s := hs2
      have hs3' : (S.swap.radOp (iU' f)) s =
          ∫ r, S.swap.radKernel s r * (iU' f) r ∂S.swap.radNu := hs3
      rw [hs1.2, hs2', hs3']
      let f_fn : ℝ → ℝ := (iU' f : ℝ → ℝ)
      change (∫ y, Function.swap S.radKernel s y * f y ∂S.radMu) =
        ∫ r, S.swap.radKernel s r * f_fn r ∂S.swap.radNu
      rw [S.swap_radNu]
      refine integral_congr_ae ?_
      have h4 : f_fn =ᵐ[S.radMu] (f : ℝ → ℝ) := by
        have h : f_fn =ᵐ[S.swap.radNu] (f : ℝ → ℝ) := Lp.coeFn_compMeasurePreserving f hmpU'
        rwa [S.swap_radNu] at h
      filter_upwards [h4] with r hr
      dsimp only [Function.swap]
      rw [S.radKernel_swap, hr]
    have hcpt_adj : IsCompactOperator (S.radOp†) := by
      rw [hadj_eq]
      exact (hswap_cpt.comp_clm iU').clm_comp iV'
    have := Scout3HS.isCompactOperator_adjoint (S.radOp†) hcpt_adj
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  · exact S.radOp_compact_of_r_le_two hr.le

/-! ### Cylindrical space `(cylMu, cylNu, cylKernel, cylOp)`, `LogBound`, and `dilationMode` -/

lemma uLog_facts : MovingPlanes.ProfileFacts E.P S.uLog :=
  (S.physU.2.2.2.2.2 S.pole S.pole_norm).2.2.2

lemma vLog_facts : MovingPlanes.ProfileFacts E.Q S.vLog :=
  (S.physV.2.2.2.2.2 S.pole S.pole_norm).2.2.2

lemma uLog_pos (t : ℝ) : 0 < S.uLog t := S.uLog_facts.1 t
lemma vLog_pos (s : ℝ) : 0 < S.vLog s := S.vLog_facts.1 s

lemma uLog_contDiff : ContDiff ℝ 1 S.uLog := S.uLog_facts.2.2.2.2.2.2.1
lemma vLog_contDiff : ContDiff ℝ 1 S.vLog := S.vLog_facts.2.2.2.2.2.2.1

def cylMu : Measure ℝ :=
  volume.withDensity (fun t : ℝ => ENNReal.ofReal (S.cylMass⁻¹ * S.uLog t ^ (E.P + 1)))

def cylNu : Measure ℝ :=
  volume.withDensity (fun s : ℝ => ENNReal.ofReal (S.cylMass⁻¹ * S.vLog s ^ (E.Q + 1)))

lemma swap_cylMu : S.swap.cylMu = S.cylNu := by
  unfold cylMu cylNu
  rw [S.swap_cylMass]
  rfl

lemma swap_cylNu : S.swap.cylNu = S.cylMu := by
  unfold cylMu cylNu
  rw [S.swap_cylMass]
  rfl

lemma mp_expU : MeasurePreserving Real.exp S.cylMu S.radMu := by
  have hP1 : 0 < E.P + 1 := by linarith [S.ids.P_pos]
  have haP : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; exact div_mul_cancel₀ _ hP1.ne'
  have hmeas_c : Measurable (fun t : ℝ => ENNReal.ofReal (S.cylMass⁻¹ * S.uLog t ^ (E.P + 1))) :=
    (measurable_const.mul ((S.uLog_contDiff.continuous.measurable).pow_const _)).ennreal_ofReal
  refine ⟨Real.continuous_exp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply Real.continuous_exp.measurable hs,
    cylMu, withDensity_apply _ (Real.continuous_exp.measurable hs),
    S.radMu_eq_withDensity, withDensity_apply _ hs]
  have himg : Real.exp '' (Real.exp ⁻¹' s) = s ∩ Ioi 0 := by
    ext r; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, Real.exp_pos t⟩
    · rintro ⟨hr, hr0⟩; exact ⟨Real.log r, by simpa [Real.exp_log hr0] using hr, Real.exp_log hr0⟩
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Real.exp ⁻¹' s) (f := Real.exp) (f' := Real.exp)
    (Real.continuous_exp.measurable hs)
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun r => if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
      S.U (r • S.pole) ^ (E.P + 1)) else 0)
  rw [himg] at hchange
  have hR_eq : (∫⁻ r in s, if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) else 0) =
      ∫⁻ r in s ∩ Ioi 0, if 0 < r then ENNReal.ofReal (S.cylMass⁻¹ * r ^ (n - 1) *
        S.U (r • S.pole) ^ (E.P + 1)) else 0 := by
    rw [← lintegral_indicator hs, ← lintegral_indicator (hs.inter measurableSet_Ioi)]
    refine lintegral_congr fun r => ?_
    by_cases hrs : r ∈ s
    · by_cases hr : 0 < r
      · simp [hrs, hr]
      · have hnot : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hr h.2
        simp [hrs, hr, hnot]
    · have hnot : r ∉ s ∩ Ioi (0 : ℝ) := fun h => hrs h.1
      simp [hrs, hnot]
  rw [hR_eq, hchange]
  refine setLIntegral_congr_fun (Real.continuous_exp.measurable hs) fun t _ => ?_
  have het : 0 < Real.exp t := Real.exp_pos t
  have hUt : 0 < S.U (Real.exp t • S.pole) := S.regU.pos _ (by
    intro h0; have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg het.le, S.pole_norm, mul_one, norm_zero] at this
    exact het.ne' this)
  simp only [het, ↓reduceIte, abs_of_pos het]
  rw [← ENNReal.ofReal_mul het.le]
  congr 1
  unfold uLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
  rw [mul_rpow (Real.exp_pos _).le hUt.le, ← Real.exp_mul, mul_right_comm, haP]
  have hpow : Real.exp t * Real.exp t ^ (n - 1) = Real.exp ((n : ℝ) * t) := by
    have hn1 : 1 ≤ n := S.dim_ge_one
    rw [← pow_succ', Nat.sub_add_cancel hn1, ← Real.exp_nat_mul]
  calc S.cylMass⁻¹ * (Real.exp ((n : ℝ) * t) * S.U (Real.exp t • S.pole) ^ (E.P + 1))
      = Real.exp t * (S.cylMass⁻¹ * Real.exp t ^ (n - 1) * S.U (Real.exp t • S.pole) ^ (E.P + 1)) := by
        rw [← hpow]; ring

lemma mp_expV : MeasurePreserving Real.exp S.cylNu S.radNu := by
  rw [← S.swap_cylMu, ← S.swap_radMu]; exact S.swap.mp_expU

lemma cylMu_prob : IsProbabilityMeasure S.cylMu := by
  have := S.radMu_prob
  refine ⟨?_⟩
  have hmap := congrArg (fun μ : Measure ℝ => μ univ) S.mp_expU.map_eq
  rw [Measure.map_apply Real.continuous_exp.measurable MeasurableSet.univ, preimage_univ] at hmap
  rw [hmap, measure_univ]

lemma cylNu_prob : IsProbabilityMeasure S.cylNu := by
  rw [← S.swap_cylMu]; exact S.swap.cylMu_prob

lemma cylMu_nullSingleton : NullSingletonClass S.cylMu := by
  rw [cylMu]; exact ⟨fun t => withDensity_absolutelyContinuous _ _ (measure_singleton t)⟩

lemma cylNu_nullSingleton : NullSingletonClass S.cylNu := by
  rw [← S.swap_cylMu]; exact S.swap.cylMu_nullSingleton

lemma cylMu_Iio_pos (t : ℝ) : 0 < S.cylMu (Iio t) := by
  rw [cylMu, withDensity_apply _ measurableSet_Iio]
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (S.cylMass⁻¹ * S.uLog x ^ (E.P + 1))) :=
    (measurable_const.mul ((S.uLog_contDiff.continuous.measurable).pow_const _)).ennreal_ofReal
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, lintegral_eq_zero_iff hmeas] at h0
  have hfalse : ∀ᵐ x ∂volume.restrict (Iio t), False := by
    filter_upwards [h0] with x hx
    exact (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr S.cylMass_pos)
      (rpow_pos_of_pos (S.uLog_pos x) _))).ne' hx
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
  have hpos : (0 : ℝ≥0∞) < volume (Iio t) := by rw [Real.volume_Iio]; exact ENNReal.zero_lt_top
  exact hpos.ne' hfalse

lemma cylNu_Iio_pos (s : ℝ) : 0 < S.cylNu (Iio s) := by
  rw [← S.swap_cylMu]; exact S.swap.cylMu_Iio_pos s

lemma mp_logU : MeasurePreserving Real.log S.radMu S.cylMu := by
  refine ⟨Real.measurable_log, ?_⟩
  ext s hs
  rw [Measure.map_apply Real.measurable_log hs, ← S.mp_expU.map_eq,
    Measure.map_apply Real.continuous_exp.measurable (Real.measurable_log hs)]
  have hpre : Real.exp ⁻¹' (Real.log ⁻¹' s) = s := by
    ext t; simp [Real.log_exp]
  rw [hpre]

lemma mp_logV : MeasurePreserving Real.log S.radNu S.cylNu := by
  rw [← S.swap_radMu, ← S.swap_cylMu]; exact S.swap.mp_logU

def expIsoU : Riesz.L2 S.radMu ≃ₗᵢ[ℝ] Riesz.L2 S.cylMu where
  toLinearEquiv :=
    { toFun := lpCompLI Real.exp S.mp_expU
      invFun := lpCompLI Real.log S.mp_logU
      map_add' := map_add (lpCompLI Real.exp S.mp_expU)
      map_smul' := map_smul (lpCompLI Real.exp S.mp_expU)
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving Real.exp S.mp_expU f) S.mp_logU,
          S.mp_logU.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f S.mp_expU), S.radMu_supp] with r hr1 hr2 hr0
        change (Lp.compMeasurePreserving Real.log S.mp_logU
          (Lp.compMeasurePreserving Real.exp S.mp_expU f)) r = f r
        have hr2' : (Lp.compMeasurePreserving Real.exp S.mp_expU f) (Real.log r) =
            f (Real.exp (Real.log r)) := hr2
        rw [hr1, Function.comp_apply, hr2', Real.exp_log hr0]
      right_inv := fun g => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving Real.log S.mp_logU g) S.mp_expU,
          S.mp_expU.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving g S.mp_logU)] with t ht1 ht2
        change (Lp.compMeasurePreserving Real.exp S.mp_expU
          (Lp.compMeasurePreserving Real.log S.mp_logU g)) t = g t
        have ht2' : (Lp.compMeasurePreserving Real.log S.mp_logU g) (Real.exp t) =
            g (Real.log (Real.exp t)) := ht2
        rw [ht1, Function.comp_apply, ht2', Real.log_exp] }
  norm_map' := (lpCompLI Real.exp S.mp_expU).norm_map'

def expIsoV : Riesz.L2 S.radNu ≃ₗᵢ[ℝ] Riesz.L2 S.cylNu where
  toLinearEquiv :=
    { toFun := lpCompLI Real.exp S.mp_expV
      invFun := lpCompLI Real.log S.mp_logV
      map_add' := map_add (lpCompLI Real.exp S.mp_expV)
      map_smul' := map_smul (lpCompLI Real.exp S.mp_expV)
      left_inv := fun f => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving Real.exp S.mp_expV f) S.mp_logV,
          S.mp_logV.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving f S.mp_expV), S.radNu_supp] with r hr1 hr2 hr0
        change (Lp.compMeasurePreserving Real.log S.mp_logV
          (Lp.compMeasurePreserving Real.exp S.mp_expV f)) r = f r
        have hr2' : (Lp.compMeasurePreserving Real.exp S.mp_expV f) (Real.log r) =
            f (Real.exp (Real.log r)) := hr2
        rw [hr1, Function.comp_apply, hr2', Real.exp_log hr0]
      right_inv := fun g => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving
            (Lp.compMeasurePreserving Real.log S.mp_logV g) S.mp_expV,
          S.mp_expV.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving g S.mp_logV)] with t ht1 ht2
        change (Lp.compMeasurePreserving Real.exp S.mp_expV
          (Lp.compMeasurePreserving Real.log S.mp_logV g)) t = g t
        have ht2' : (Lp.compMeasurePreserving Real.log S.mp_logV g) (Real.exp t) =
            g (Real.log (Real.exp t)) := ht2
        rw [ht1, Function.comp_apply, ht2', Real.log_exp] }
  norm_map' := (lpCompLI Real.exp S.mp_expV).norm_map'

lemma G_eq_haar (t s : ℝ) :
    Real.exp ((E.a - E.β) * t) * (SecantSpectrum.haarKernel S.pole S.l).K (Real.exp t) (Real.exp s) *
      Real.exp ((E.b - E.γ) * s) = S.G (t - s) := by
  have hsum : (E.a - E.β) + (E.b - E.γ) = S.l := S.ids.sumAB
  unfold SecantSpectrum.haarKernel G MovingPlanes.sphericalLag MovingPlanes.angularMass
  dsimp only
  rw [mul_right_comm, ← Real.exp_add, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  have hθ : ‖(θ : Space n)‖ = 1 := by simp
  have hp : ‖S.pole‖ = 1 := S.pole_norm
  have hsymm_norm : ∀ r : ℝ, ‖r • S.pole - (θ : Space n)‖ = ‖S.pole - r • (θ : Space n)‖ := fun r => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, hp, hθ]
    ring
  unfold riesz
  rcases le_total t s with hts | hst
  · have hsub : t - s ≤ 0 := sub_nonpos.mpr hts
    have hnorm : ‖Real.exp t • S.pole - Real.exp s • (θ : Space n)‖ =
        Real.exp s * ‖S.pole - Real.exp (-|t - s|) • (θ : Space n)‖ := by
      have heq : Real.exp t • S.pole - Real.exp s • (θ : Space n) =
          Real.exp s • (Real.exp (t - s) • S.pole - (θ : Space n)) := by
        rw [smul_sub, smul_smul, ← Real.exp_add, add_sub_cancel]
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, hsymm_norm,
        abs_of_nonpos hsub, neg_neg]
    dsimp only
    rw [hnorm, mul_rpow (Real.exp_pos s).le (norm_nonneg _), ← Real.exp_mul, ← mul_assoc,
      ← Real.exp_add, max_eq_right hsub, max_eq_left (neg_nonneg.mpr hsub)]
    congr 2
    linear_combination s * hsum
  · have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
    have hnorm : ‖Real.exp t • S.pole - Real.exp s • (θ : Space n)‖ =
        Real.exp t * ‖S.pole - Real.exp (-|t - s|) • (θ : Space n)‖ := by
      have heq : Real.exp t • S.pole - Real.exp s • (θ : Space n) =
          Real.exp t • (S.pole - Real.exp (s - t) • (θ : Space n)) := by
        rw [smul_sub, smul_smul, ← Real.exp_add, add_sub_cancel]
      rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le,
        abs_of_nonneg hsub, neg_sub]
    dsimp only
    rw [hnorm, mul_rpow (Real.exp_pos t).le (norm_nonneg _), ← Real.exp_mul, ← mul_assoc,
      ← Real.exp_add, max_eq_left hsub, max_eq_right (neg_nonpos.mpr hsub)]
    congr 2
    linear_combination t * hsum

def cylKernel (t s : ℝ) : ℝ := S.cylMass * S.G (t - s) / (S.uLog t * S.vLog s)

lemma radKernel_exp_eq_cylKernel (t s : ℝ) :
    S.radKernel (Real.exp t) (Real.exp s) = S.cylKernel t s := by
  have het : 0 < Real.exp t := Real.exp_pos t
  have hes : 0 < Real.exp s := Real.exp_pos s
  unfold radKernel cylKernel
  simp only [not_le.mpr het, not_le.mpr hes, or_self, ↓reduceIte]
  have hX : S.Xray (Real.exp t) = Real.exp (-(E.a - E.β) * t) * S.uLog t := by
    rw [S.Xray_eq_rpow_U het]
    unfold uLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hY : S.Yray (Real.exp s) = Real.exp (-(E.b - E.γ) * s) * S.vLog s := by
    rw [S.Yray_eq_rpow_V hes]
    unfold vLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hX, hY, ← S.G_eq_haar t s]
  have h1 : Real.exp (-(E.a - E.β) * t) = (Real.exp ((E.a - E.β) * t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h2 : Real.exp (-(E.b - E.γ) * s) = (Real.exp ((E.b - E.γ) * s))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [h1, h2]
  field_simp [(Real.exp_pos _).ne', (S.uLog_pos t).ne', (S.vLog_pos s).ne']

lemma G_meas : Measurable S.G := by
  unfold G MovingPlanes.sphericalLag MovingPlanes.angularMass
  have h1 : Measurable (fun z : ℝ =>
      Real.exp (-(E.b - E.γ) * max z 0 - (E.a - E.β) * max (-z) 0)) := by
    fun_prop
  have h2 : Measurable (fun p : ℝ × sphere (0 : Space n) 1 =>
      ‖S.pole - Real.exp (-|p.1|) • (p.2 : Space n)‖ ^ (-S.l)) := by
    fun_prop
  exact h1.mul h2.stronglyMeasurable.integral_prod_right'.measurable

lemma cylKernel_meas : Measurable (Function.uncurry S.cylKernel) := by
  have hG := S.G_meas
  have hu := S.uLog_contDiff.continuous.measurable
  have hv := S.vLog_contDiff.continuous.measurable
  unfold Function.uncurry cylKernel
  fun_prop

lemma cylKernel_nonneg (t s : ℝ) : 0 ≤ S.cylKernel t s := by
  rw [← S.radKernel_exp_eq_cylKernel]; exact S.radKernel_nonneg _ _

lemma cylLaw : Hardy.Law S.cylMu S.cylNu S.cylKernel := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  have := S.radMu_prob
  have := S.radNu_prob
  have hmpU := S.mp_expU
  have hmpV := S.mp_expV
  have hemb_exp : MeasurableEmbedding Real.exp :=
    Real.continuous_exp.measurable.measurableEmbedding Real.exp_injective
  have hemb_prod : MeasurableEmbedding (Prod.map Real.exp Real.exp) :=
    hemb_exp.prodMap hemb_exp
  have hmp_prod : MeasurePreserving (Prod.map Real.exp Real.exp)
      (S.cylMu.prod S.cylNu) (S.radMu.prod S.radNu) := hmpU.prod hmpV
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hmp_prod.integrable_comp_emb hemb_prod).mpr S.radLaw.joint
    refine h1.congr (.of_forall fun p => ?_)
    exact S.radKernel_exp_eq_cylKernel p.1 p.2
  · filter_upwards [hmpU.quasiMeasurePreserving.ae S.radLaw.row] with t ht
    have hi : Integrable (S.cylKernel t) S.cylNu := by
      have h1 := (hmpV.integrable_comp_emb hemb_exp).mpr ht.1
      exact h1.congr (.of_forall fun s => S.radKernel_exp_eq_cylKernel t s)
    refine ⟨hi, ?_⟩
    have hcomp := hmpV.integral_comp hemb_exp (S.radKernel (Real.exp t))
    rw [← ht.2, ← hcomp]
    exact integral_congr_ae (.of_forall fun s => (S.radKernel_exp_eq_cylKernel t s).symm)
  · filter_upwards [hmpV.quasiMeasurePreserving.ae S.radLaw.col] with s hs
    have hi : Integrable (Function.swap S.cylKernel s) S.cylMu := by
      have h1 := (hmpU.integrable_comp_emb hemb_exp).mpr hs.1
      exact h1.congr (.of_forall fun t => S.radKernel_exp_eq_cylKernel t s)
    refine ⟨hi, ?_⟩
    have hcomp := hmpU.integral_comp hemb_exp (Function.swap S.radKernel (Real.exp s))
    rw [← hs.2, ← hcomp]
    exact integral_congr_ae (.of_forall fun t => (S.radKernel_exp_eq_cylKernel t s).symm)

def cylOp : Riesz.L2 S.cylNu →L[ℝ] Riesz.L2 S.cylMu :=
  have := S.cylMu_prob
  have := S.cylNu_prob
  Compactness.condOp S.cylLaw S.cylKernel_meas (.of_forall fun t => .of_forall (S.cylKernel_nonneg t))

lemma cylOp_represents : Riesz.Represents S.cylOp S.cylKernel :=
  have := S.cylMu_prob
  have := S.cylNu_prob
  Compactness.condOp_represents S.cylLaw S.cylKernel_meas
    (.of_forall fun t => .of_forall (S.cylKernel_nonneg t))

lemma cylOp_adj_represents : Riesz.Represents (S.cylOp†) (Function.swap S.cylKernel) := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  exact schurOp_adjoint_representsGen S.cylKernel_meas.aestronglyMeasurable
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Compactness.law_row_enorm S.cylLaw (.of_forall fun t => .of_forall (S.cylKernel_nonneg t)))
    (Compactness.law_col_enorm S.cylLaw S.cylKernel_meas
      (.of_forall fun t => .of_forall (S.cylKernel_nonneg t)))

lemma cylOp_eq :
    S.cylOp = S.expIsoU.toLinearIsometry.toContinuousLinearMap.comp
      (S.radOp.comp S.expIsoV.symm.toLinearIsometry.toContinuousLinearMap) := by
  have hemb_exp : MeasurableEmbedding Real.exp :=
    Real.continuous_exp.measurable.measurableEmbedding Real.exp_injective
  ext g : 1
  apply Lp.ext
  have h1 := S.cylOp_represents g
  have h2 := Lp.coeFn_compMeasurePreserving (S.radOp (S.expIsoV.symm g)) S.mp_expU
  have h3 := S.mp_expU.quasiMeasurePreserving.ae_eq_comp
    ((S.radOp_represents (S.expIsoV.symm g)).mono fun r hr => hr.2)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  change (S.cylOp g) t = (S.expIsoU (S.radOp (S.expIsoV.symm g))) t
  have ht2' : (S.expIsoU (S.radOp (S.expIsoV.symm g))) t =
      (S.radOp (S.expIsoV.symm g)) (Real.exp t) := ht2
  have ht3' : (S.radOp (S.expIsoV.symm g)) (Real.exp t) =
      ∫ r, S.radKernel (Real.exp t) r * (S.expIsoV.symm g) r ∂S.radNu := ht3
  rw [ht1.2, ht2', ht3']
  have hcomp := S.mp_expV.integral_comp hemb_exp
    (fun r => S.radKernel (Real.exp t) r * (S.expIsoV.symm g) r)
  rw [← hcomp]
  refine integral_congr_ae ?_
  have h4 := S.mp_expV.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving g S.mp_logV)
  filter_upwards [h4] with s hs
  have hs' : (S.expIsoV.symm g) (Real.exp s) = g (Real.log (Real.exp s)) := hs
  rw [hs', Real.log_exp, S.radKernel_exp_eq_cylKernel]

lemma cylOp_compact : IsCompactOperator S.cylOp := by
  rw [S.cylOp_eq]
  exact (S.radOp_compact.comp_clm S.expIsoV.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    S.expIsoU.toLinearIsometry.toContinuousLinearMap

lemma G_rev (z : ℝ) :
    MovingPlanes.sphericalLag S.l (E.b - E.γ) (E.a - E.β) S.pole z = S.G (-z) := by
  unfold G MovingPlanes.sphericalLag
  simp only [neg_neg, abs_neg]
  congr 2; ring

lemma radial_row_u :
    MovingPlanes.Window S.uLog (fun s => S.vLog s ^ E.Q) ∧
      S.uLog = MovingPlanes.lag S.G (fun s => S.vLog s ^ E.Q) := by
  have := S.neZero
  have hids := S.ids
  have hbQ : (n : ℝ) - E.b = E.b * E.Q := by
    have h1 : E.b * (E.Q + 1) = (n : ℝ) := by
      unfold Exponents.b; exact div_mul_cancel₀ _ (by linarith [hids.Q_pos])
    linarith
  exact MovingPlanes.radial_row S.pole_norm S.l_pos S.l_lt_n hids.A_pos hids.B_pos
    E.admissible.right hids.Q_pos hids.sumAB hbQ S.regU S.regV S.physV.2.1 S.rowU

lemma radial_row_v :
    MovingPlanes.Window S.vLog (fun t => S.uLog t ^ E.P) ∧
      S.vLog = MovingPlanes.lag (fun z => S.G (-z)) (fun t => S.uLog t ^ E.P) := by
  have h := S.swap.radial_row_u
  have heqG : S.swap.G = fun z => S.G (-z) := funext S.G_rev
  rw [heqG] at h
  exact h

lemma G_integrable : Integrable S.G volume := by
  have hids := S.ids
  have hvQ_cont : Continuous (fun s => S.vLog s ^ E.Q) :=
    S.vLog_contDiff.continuous.rpow_const fun s => Or.inl (S.vLog_pos s).ne'
  have hpos0 : 0 < MovingPlanes.lag S.G (fun s => S.vLog s ^ E.Q) 0 := by
    rw [← congrFun S.radial_row_u.2 0]; exact S.uLog_pos 0
  exact MovingPlanes.kernel_of_row S.pole_norm S.l_pos hids.A_pos hids.B_pos
    hvQ_cont (fun s => rpow_pos_of_pos (S.vLog_pos s) _) hpos0

lemma G_pos_of_ne {z : ℝ} (hz : z ≠ 0) : 0 < S.G z := by
  have hsurf_pos : 0 < (SecantSpectrum.surface n).real univ :=
    SecantSpectrum.surface_pos S.dim_ge_one
  unfold G MovingPlanes.sphericalLag MovingPlanes.angularMass
  refine mul_pos (Real.exp_pos _) ?_
  have hr_lt : Real.exp (-|z|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))
  have hr_pos : 0 < Real.exp (-|z|) := Real.exp_pos _
  have hlow : (2 : ℝ) ^ (-S.l) * (SecantSpectrum.surface n).real univ ≤
      ∫ y : sphere (0 : Space n) 1, ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ ^ (-S.l)
        ∂(volume : Measure (Space n)).toSphere := by
    have hint : Integrable (fun y : sphere (0 : Space n) 1 =>
        ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ ^ (-S.l))
        (volume : Measure (Space n)).toSphere := by
      have hm : Measurable (fun y : sphere (0 : Space n) 1 =>
          ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ ^ (-S.l)) := by fun_prop
      refine Integrable.of_bound hm.aestronglyMeasurable ((1 - Real.exp (-|z|)) ^ (-S.l))
        (.of_forall fun y => ?_)
      have hy : ‖(y : Space n)‖ = 1 := by simp
      have hge : 1 - Real.exp (-|z|) ≤ ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ := by
        simpa [S.pole_norm, norm_smul, hy, Real.norm_of_nonneg hr_pos.le] using
          norm_sub_norm_le S.pole (Real.exp (-|z|) • (y : Space n))
      rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
      exact rpow_le_rpow_of_nonpos (sub_pos.mpr hr_lt) hge (neg_nonpos.mpr S.l_pos.le)
    calc (2 : ℝ) ^ (-S.l) * (SecantSpectrum.surface n).real univ
        = ∫ _ : sphere (0 : Space n) 1, (2 : ℝ) ^ (-S.l) ∂(volume : Measure (Space n)).toSphere := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono (integrable_const _) hint fun y => ?_
          have hy : ‖(y : Space n)‖ = 1 := by simp
          have hge0 : 0 < ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ := by
            have h1 : 1 - Real.exp (-|z|) ≤ ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ := by
              simpa [S.pole_norm, norm_smul, hy, Real.norm_of_nonneg hr_pos.le] using
                norm_sub_norm_le S.pole (Real.exp (-|z|) • (y : Space n))
            linarith
          have hle2 : ‖S.pole - Real.exp (-|z|) • (y : Space n)‖ ≤ 2 := by
            calc ‖S.pole - Real.exp (-|z|) • (y : Space n)‖
                ≤ ‖S.pole‖ + ‖Real.exp (-|z|) • (y : Space n)‖ := norm_sub_le _ _
              _ = 1 + Real.exp (-|z|) := by rw [S.pole_norm, norm_smul, Real.norm_of_nonneg hr_pos.le, hy, mul_one]
              _ ≤ 2 := by linarith
          exact rpow_le_rpow_of_nonpos hge0 hle2 (neg_nonpos.mpr S.l_pos.le)
  exact (mul_pos (rpow_pos_of_pos (by norm_num) _) hsurf_pos).trans_le hlow

/-- Global logarithmic derivative bound `|u'/u| ≤ L, |v'/v| ≤ L` for ANY `CenteredSolution E`
(both weighted and unweighted, all `0 < E.α < n`, all `0 < E.P, E.Q` with `E.P * E.Q > 1`). -/
lemma logBound : TailsAndChart.LogBound S.uLog ∧ TailsAndChart.LogBound S.vLog := by
  have hids := S.ids
  have hP0 : 0 < E.P := hids.P_pos
  have hQ0 : 0 < E.Q := hids.Q_pos
  -- WindowRatio for `uLog` and `vLog` from `MovingPlanes.Window`
  have hwinU : TailsAndChart.WindowRatio S.uLog := by
    obtain ⟨A, hA, hwin, _⟩ := S.radial_row_u.1
    refine ⟨A + 1, by linarith, fun x y hxy => ?_⟩
    exact (hwin x y (by rwa [dist_comm])).trans (by linarith [S.uLog_pos x])
  have hwinV : TailsAndChart.WindowRatio S.vLog := by
    obtain ⟨A, hA, hwin, _⟩ := S.radial_row_v.1
    refine ⟨A + 1, by linarith, fun x y hxy => ?_⟩
    exact (hwin x y (by rwa [dist_comm])).trans (by linarith [S.vLog_pos x])
  -- Convert `MovingPlanes.lag` to `TailsAndChart.conv`
  have hlag_conv : ∀ {K f : ℝ → ℝ} (t : ℝ), MovingPlanes.lag K f t = TailsAndChart.conv K f t := by
    intro K f t
    unfold MovingPlanes.lag TailsAndChart.conv
    have h := integral_sub_left_eq_self (fun z => K z * f (t - z)) volume t
    simpa only [sub_sub_cancel] using h
  have heqU : ∀ t, S.uLog t = Real.exp (0 * TailsAndChart.ψ t) *
      TailsAndChart.conv S.G (TailsAndChart.power E.Q S.vLog) t := fun t => by
    simp only [zero_mul, Real.exp_zero, one_mul, ← hlag_conv]
    exact congrFun S.radial_row_u.2 t
  have heqV : ∀ s, S.vLog s = Real.exp (0 * TailsAndChart.ψ s) *
      TailsAndChart.conv (fun z => S.G (-z)) (TailsAndChart.power E.P S.uLog) s := fun s => by
    simp only [zero_mul, Real.exp_zero, one_mul, ← hlag_conv]
    exact congrFun S.radial_row_v.2 s
  have hG_int : Integrable S.G volume := S.G_integrable
  have hG_pos : ∀ᵐ z ∂volume, 0 < S.G z :=
    ((volume : Measure ℝ).ae_ne 0).mono fun _ hz => S.G_pos_of_ne hz
  have hG_sep : MovingPlanes.Separated S.G :=
    MovingPlanes.sphericalLag_separated S.pole_norm S.l_pos hids.A_pos.le hids.B_pos.le
  have hGr_int : Integrable (fun z => S.G (-z)) volume := hG_int.comp_neg
  have hGr_pos : ∀ᵐ z ∂volume, 0 < S.G (-z) :=
    ((volume : Measure ℝ).ae_ne 0).mono fun _ hz => S.G_pos_of_ne (neg_ne_zero.mpr hz)
  have hGr_sep : MovingPlanes.Separated (fun z => S.G (-z)) := by
    have heq : (fun z => S.G (-z)) = MovingPlanes.sphericalLag S.l (E.b - E.γ) (E.a - E.β) S.pole :=
      funext fun z => (S.G_rev z).symm
    rw [heq]
    exact MovingPlanes.sphericalLag_separated S.pole_norm S.l_pos hids.B_pos.le hids.A_pos.le
  obtain ⟨Bu, hBu⟩ := S.uLog_facts.2.1
  obtain ⟨Bv, hBv⟩ := S.vLog_facts.2.1
  have hBu0 : 0 ≤ Bu := (norm_nonneg _).trans (hBu 0)
  have hBv0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv 0)
  have hup_cont : Continuous (TailsAndChart.power E.P S.uLog) :=
    S.uLog_contDiff.continuous.rpow_const fun t => Or.inl (S.uLog_pos t).ne'
  have hvp_cont : Continuous (TailsAndChart.power E.Q S.vLog) :=
    S.vLog_contDiff.continuous.rpow_const fun s => Or.inl (S.vLog_pos s).ne'
  have hup_pos : ∀ t, 0 < TailsAndChart.power E.P S.uLog t := fun t => rpow_pos_of_pos (S.uLog_pos t) _
  have hvp_pos : ∀ s, 0 < TailsAndChart.power E.Q S.vLog s := fun s => rpow_pos_of_pos (S.vLog_pos s) _
  have hup_bdd : ∀ t, ‖TailsAndChart.power E.P S.uLog t‖ ≤ Bu ^ E.P := fun t => by
    rw [Real.norm_of_nonneg (hup_pos t).le]
    exact rpow_le_rpow (S.uLog_pos t).le ((le_abs_self _).trans (hBu t)) hP0.le
  have hvp_bdd : ∀ s, ‖TailsAndChart.power E.Q S.vLog s‖ ≤ Bv ^ E.Q := fun s => by
    rw [Real.norm_of_nonneg (hvp_pos s).le]
    exact rpow_le_rpow (S.vLog_pos s).le ((le_abs_self _).trans (hBv s)) hQ0.le
  have hup_win := hwinU.power S.uLog_pos hP0
  have hvp_win := hwinV.power S.vLog_pos hQ0
  obtain ⟨A, hA, a, ha, hl⟩ :=
    TailsAndChart.powered_cost hG_int hG_pos hG_sep hvp_cont hvp_pos hvp_bdd hvp_win S.uLog_pos hP0 heqU
  obtain ⟨B, hB, b, hb, hr⟩ :=
    TailsAndChart.powered_cost hGr_int hGr_pos hGr_sep hup_cont hup_pos hup_bdd hup_win S.vLog_pos hQ0 heqV
  let L : ℝ := A + B
  have hL : 0 ≤ L := add_nonneg hA hB
  have hmod : ∀ r, 0 ≤ r → r ≤ min a b →
      MovingPlanes.Modulus (TailsAndChart.power E.P S.uLog) r (2 * L * r) ∧
      MovingPlanes.Modulus (TailsAndChart.power E.Q S.vLog) r (2 * L * r) := fun r hr0 hrs => by
    let D : Set ℝ := {d : ℝ | 0 ≤ d ∧
      MovingPlanes.Modulus (TailsAndChart.power E.P S.uLog) r d ∧
      MovingPlanes.Modulus (TailsAndChart.power E.Q S.vLog) r d}
    have hD_ne : D.Nonempty := ⟨1, zero_le_one,
      fun x y _ => by simpa using sub_le_self (TailsAndChart.power E.P S.uLog x) (hup_pos y).le,
      fun x y _ => by simpa using sub_le_self (TailsAndChart.power E.Q S.vLog x) (hvp_pos y).le⟩
    let d := sInf D
    have hd : 0 ≤ d := le_csInf hD_ne fun _ h => h.1
    have hmem : d ∈ D := by
      refine ⟨hd, fun x y hy => ?_, fun x y hy => ?_⟩
      · rw [← div_le_iff₀ (hup_pos x)]
        exact le_csInf hD_ne fun _ h => (div_le_iff₀ (hup_pos x)).mpr (h.2.1 x y hy)
      · rw [← div_le_iff₀ (hvp_pos x)]
        exact le_csInf hD_ne fun _ h => (div_le_iff₀ (hvp_pos x)).mpr (h.2.2 x y hy)
    have h' : L * r + d / 2 ∈ D := by
      refine ⟨by positivity, fun x y hy => ?_, fun x y hy => ?_⟩
      · exact (hl r hr0 (le_min_iff.mp hrs).1 d hd hmem.2.2 x y hy).trans
          (mul_le_mul_of_nonneg_right (by unfold L; nlinarith) (hup_pos x).le)
      · exact (hr r hr0 (le_min_iff.mp hrs).2 d hd hmem.2.1 x y hy).trans
          (mul_le_mul_of_nonneg_right (by unfold L; nlinarith) (hvp_pos x).le)
    have hle : d ≤ L * r + d / 2 := csInf_le ⟨0, fun _ h => h.1⟩ h'
    have hfin : d ≤ 2 * L * r := by linarith
    exact ⟨fun x y hy => (hmem.2.1 x y hy).trans (mul_le_mul_of_nonneg_right hfin (hup_pos x).le),
      fun x y hy => (hmem.2.2 x y hy).trans (mul_le_mul_of_nonneg_right hfin (hvp_pos x).le)⟩
  have hlog_of_mod : ∀ {f : ℝ → ℝ} {m : ℝ}, 0 < m → (∀ t, 0 < f t) → Differentiable ℝ f →
      TailsAndChart.WindowRatio (TailsAndChart.power m f) →
      (∀ r, 0 ≤ r → r ≤ min a b → MovingPlanes.Modulus (TailsAndChart.power m f) r (2 * L * r)) →
      TailsAndChart.LogBound f := by
    intro f m hm hfp hfd hfw hfm
    obtain ⟨M, hM, hMw⟩ := hfw
    have hR : 0 < min (min a b) 1 := lt_min (lt_min ha hb) one_pos
    have hlog_pow : TailsAndChart.LogBound (TailsAndChart.power m f) := by
      refine ⟨2 * L * (1 + M), by positivity, fun x => ?_⟩
      rw [← Real.norm_eq_abs]
      apply norm_deriv_le_of_lip' (by have := rpow_pos_of_pos (hfp x) m; positivity)
      filter_upwards [Metric.closedBall_mem_nhds x hR] with y hy
      rw [← dist_eq_norm y x]
      have hdist : dist x y ≤ min (min a b) 1 := (dist_comm x y).trans_le (Metric.mem_closedBall.mp hy)
      have h1 := hfm (dist x y) dist_nonneg (le_min_iff.mp hdist).1 x y le_rfl
      have h2 := hfm (dist x y) dist_nonneg (le_min_iff.mp hdist).1 y x (dist_comm y x).le
      have h3 := hMw x y (by rw [dist_comm]; exact (le_min_iff.mp hdist).2)
      have h4 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (by positivity : 0 ≤ 2 * L) (dist_nonneg (x := x) (y := y)))
      rw [dist_comm y x, Real.norm_eq_abs, abs_le]
      constructor
      · have hnn : 0 ≤ 2 * L * M * TailsAndChart.power m f x * dist x y :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hM.le) (rpow_pos_of_pos (hfp x) m).le)
            dist_nonneg
        nlinarith only [h1, hnn]
      · have hnn : 0 ≤ 2 * L * TailsAndChart.power m f x * dist x y :=
          mul_nonneg (mul_nonneg (by positivity) (rpow_pos_of_pos (hfp x) m).le) dist_nonneg
        nlinarith only [h2, h4, hnn]
    obtain ⟨K, hK, hKb⟩ := hlog_pow
    refine ⟨K / m, by positivity, fun t => ?_⟩
    have he : deriv (TailsAndChart.power m f) t = deriv f t * m * f t ^ (m - 1) :=
      ((hfd t).hasDerivAt.rpow_const (Or.inl (hfp t).ne')).deriv
    have ht := hKb t
    rw [he, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos (rpow_pos_of_pos (hfp t) _)] at ht
    apply le_of_mul_le_mul_right _ (mul_pos hm (rpow_pos_of_pos (hfp t) (m - 1)))
    rw [← mul_assoc]
    refine ht.trans_eq ?_
    unfold TailsAndChart.power
    rw [rpow_sub_one (hfp t).ne']
    field_simp [(hfp t).ne', hm.ne']
  exact ⟨hlog_of_mod hP0 S.uLog_pos (S.uLog_contDiff.differentiable one_ne_zero) hup_win
      (fun r hr0 hrs => (hmod r hr0 hrs).1),
    hlog_of_mod hQ0 S.vLog_pos (S.vLog_contDiff.differentiable one_ne_zero) hvp_win
      (fun r hr0 hrs => (hmod r hr0 hrs).2)⟩

/-- Cylindrical dilation singular pair `(hD, kD)` in `L²(S.cylMu) × L²(S.cylNu)`. -/
lemma cylDilation_exists :
    ∃ (hD : Riesz.L2 S.cylMu) (kD : Riesz.L2 S.cylNu),
      hD ≠ 0 ∧ kD ≠ 0 ∧
      (∀ᵐ t ∂S.cylMu, hD t = deriv S.uLog t / S.uLog t) ∧
      (∀ᵐ s ∂S.cylNu, kD s = deriv S.vLog s / S.vLog s) ∧
      S.cylOp kD = E.Q⁻¹ • hD ∧
      (S.cylOp†) hD = E.P⁻¹ • kD ∧
      hD = (E.P * E.Q) • S.cylOp ((S.cylOp†) hD) := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  have hids := S.ids
  obtain ⟨⟨Lu, hLu, hbu⟩, ⟨Lv, hLv, hbv⟩⟩ := S.logBound
  let M := max Lu Lv
  have hM : 0 ≤ M := hLu.trans (le_max_left _ _)
  have hbu' : ∀ t, |deriv S.uLog t| ≤ M * S.uLog t := fun t =>
    (hbu t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.uLog_pos t).le)
  have hbv' : ∀ s, |deriv S.vLog s| ≤ M * S.vLog s := fun s =>
    (hbv s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.vLog_pos s).le)
  have heqL : ∀ t, Integrable (fun s => S.G (t - s) * S.vLog s ^ E.Q) volume ∧
      S.uLog t = ∫ s, S.G (t - s) * S.vLog s ^ E.Q := fun t => by
    have he := congrFun S.radial_row_u.2 t
    refine ⟨?_, he⟩
    by_contra hni
    exact (S.uLog_pos t).ne' (he.trans (integral_undef hni))
  have heqR : ∀ s, Integrable (fun t => S.G (t - s) * S.uLog t ^ E.P) volume ∧
      S.vLog s = ∫ t, S.G (t - s) * S.uLog t ^ E.P := fun s => by
    have he := congrFun S.radial_row_v.2 s
    have he' : S.vLog s = ∫ t, S.G (t - s) * S.uLog t ^ E.P := by
      simpa only [MovingPlanes.lag, neg_sub] using he
    refine ⟨?_, he'⟩
    by_contra hni
    exact (S.vLog_pos s).ne' (he'.trans (integral_undef hni))
  have hu_en : Integrable (fun t => S.uLog t ^ (E.P + 1)) volume ∧
      (∫ t, S.uLog t ^ (E.P + 1)) = S.cylMass := by
    have hint := S.uLog_facts.2.2.2.2.2.2.2.1 (E.P + 1) (by linarith [hids.P_pos])
    refine ⟨hint, ?_⟩
    have h1 : S.cylMu univ = 1 := measure_univ
    rw [cylMu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hof := ofReal_integral_eq_lintegral_ofReal (hint.const_mul S.cylMass⁻¹)
      (.of_forall fun t => mul_nonneg (inv_nonneg.mpr S.cylMass_pos.le) (rpow_nonneg (S.uLog_pos t).le _))
    rw [h1] at hof
    have h2 : ENNReal.ofReal (∫ t, S.cylMass⁻¹ * S.uLog t ^ (E.P + 1)) = ENNReal.ofReal 1 := by
      simpa [ENNReal.ofReal_one] using hof
    have h3 : (∫ t, S.cylMass⁻¹ * S.uLog t ^ (E.P + 1)) = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t =>
        mul_nonneg (inv_nonneg.mpr S.cylMass_pos.le) (rpow_nonneg (S.uLog_pos t).le _)) zero_le_one).mp h2
    rw [integral_const_mul] at h3
    calc (∫ t, S.uLog t ^ (E.P + 1))
        = S.cylMass * (S.cylMass⁻¹ * ∫ t, S.uLog t ^ (E.P + 1)) := by field_simp [S.cylMass_pos.ne']
      _ = S.cylMass := by rw [h3, mul_one]
  exact MorseCompactness.cylindrical_dilation_singular_pair
    hids.P_pos hids.Q_pos hM S.cylMass_pos S.G_meas
    (fun z => MovingPlanes.sphericalLag_nonneg _ _ _ _ z)
    S.uLog_pos S.vLog_pos
    (fun t => (S.uLog_contDiff.differentiable one_ne_zero t).hasDerivAt)
    (fun s => (S.vLog_contDiff.differentiable one_ne_zero s).hasDerivAt)
    hbu' hbv' heqL heqR hu_en S.cylMu S.cylNu rfl rfl S.cylOp
    S.cylOp_represents S.cylOp_adj_represents

def cylDilation : Riesz.L2 S.cylMu := S.cylDilation_exists.choose

def radDilation : Riesz.L2 S.radMu := S.expIsoU.symm S.cylDilation

def dilationMode : Lp ℝ 2 S.probU := S.pullU S.radDilation

lemma cylDilation_spec :
    S.cylDilation ≠ 0 ∧
      (∀ᵐ t ∂S.cylMu, S.cylDilation t = deriv S.uLog t / S.uLog t) ∧
      S.cylDilation = (E.P * E.Q) • S.cylOp ((S.cylOp†) S.cylDilation) := by
  obtain ⟨_, hne, _, hae, _, _, _, heig⟩ := S.cylDilation_exists.choose_spec
  exact ⟨hne, hae, heig⟩

lemma radDilation_ne_zero : S.radDilation ≠ 0 := fun h =>
  S.cylDilation_spec.1 (by
    have := congrArg S.expIsoU h
    simpa [radDilation] using this)

lemma dilationMode_ne_zero : S.dilationMode ≠ 0 := fun h =>
  S.radDilation_ne_zero (S.pullU.injective (by simpa [dilationMode] using h))

lemma dilationMode_radial : OddReflection.Radial S.reflectIso S.dilationMode :=
  S.pullU_radial S.radDilation

lemma radDilation_eigen :
    S.radDilation = (E.P * E.Q) • S.radOp ((S.radOp†) S.radDilation) := by
  have heig := S.cylDilation_spec.2.2
  have hadj : (S.cylOp†) = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]
    exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  rw [hadj, S.cylOp_eq] at heig
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] at heig
  have h2 := congrArg S.expIsoU.symm heig
  simpa [radDilation, map_smul] using h2

lemma dilationMode_mem_linKer : S.dilationMode ∈ S.linKer := by
  rw [S.mem_linKer_iff]
  unfold dilationMode
  rw [← S.pullV_radOp_adj, ← S.pullU_radOp, ← map_smul]
  exact congrArg S.pullU S.radDilation_eigen

/-! ### Concrete `Global.RadialData` and `Global.RadialSector` (`E.α ≤ 2`) -/

def radialTriangles (hα : E.α ≤ 2) : Global.Triangles S.radKernel := by
  have hXpos : ∀ r, 0 < r → 0 < S.Xray r := fun r hr => S.Xray_pos hr
  have hYpos : ∀ s, 0 < s → 0 < S.Yray s := fun s hs => S.Yray_pos hs
  have hXdec : StrictAntiOn S.Xray (Ioi 0) := (S.physU.2.2.2.2.2 S.pole S.pole_norm).1
  have hYdec : StrictAntiOn S.Yray (Ioi 0) := (S.physV.2.2.2.2.2 S.pole S.pole_norm).1
  match n with
  | 0 =>
    have h1 := S.dim_ge_one; omega
  | 1 =>
    refine ⟨.rays S.l S.l_pos, S.cylMass * (SecantSpectrum.surface 1).real univ, S.Xray, S.Yray,
      mul_pos S.cylMass_pos (SecantSpectrum.surface_pos one_pos),
      hXpos, hYpos, hXdec, hYdec, ?_, ?_⟩
    · intro x y hx hxy
      have hy : 0 < y := hx.trans hxy
      unfold radKernel
      simp only [not_le.mpr hx, not_le.mpr hy, or_self, ↓reduceIte]
      have hmean : (SecantSpectrum.haarKernel S.pole S.l).K x y =
          (SecantSpectrum.surface 1).real univ * Riesz.omegaOne S.l x y :=
        SecantSpectrum.haar_rays_mean S.l hx hxy
      rw [hmean]; simp only [Global.SphericalMean.value]; ring
    · intro x y hx hxy
      have hy : 0 < y := hx.trans hxy
      unfold radKernel
      simp only [not_le.mpr hx, not_le.mpr hy, or_self, ↓reduceIte]
      rw [SecantSpectrum.haar_symm S.pole_norm S.l y x]
      have hmean : (SecantSpectrum.haarKernel S.pole S.l).K x y =
          (SecantSpectrum.surface 1).real univ * Riesz.omegaOne S.l x y :=
        SecantSpectrum.haar_rays_mean S.l hx hxy
      rw [hmean]; simp only [Global.SphericalMean.value]; ring
  | m + 2 =>
    refine ⟨.polar m E.α E.admissible.order hα,
      S.cylMass * ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0),
      S.Xray, S.Yray,
      mul_pos S.cylMass_pos (mul_pos (SecantSpectrum.surface_pos (Nat.succ_pos m))
        (Riesz.meanAngle_pos m 0 (by norm_num))),
      hXpos, hYpos, hXdec, hYdec, ?_, ?_⟩
    · intro x y hx hxy
      have hy : 0 < y := hx.trans hxy
      unfold radKernel
      simp only [not_le.mpr hx, not_le.mpr hy, or_self, ↓reduceIte]
      have hmean : (SecantSpectrum.haarKernel S.pole S.l).K x y =
          ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
            Riesz.angular m E.α x y := by
        have hl : S.l = ((m : ℝ) + 2) - E.α := by unfold l; push_cast; ring
        rw [hl]
        exact SecantSpectrum.haar_polar m E.α hx hxy
      rw [hmean]; simp only [Global.SphericalMean.value]; ring
    · intro x y hx hxy
      have hy : 0 < y := hx.trans hxy
      unfold radKernel
      simp only [not_le.mpr hx, not_le.mpr hy, or_self, ↓reduceIte]
      rw [SecantSpectrum.haar_symm S.pole_norm S.l y x]
      have hmean : (SecantSpectrum.haarKernel S.pole S.l).K x y =
          ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
            Riesz.angular m E.α x y := by
        have hl : S.l = ((m : ℝ) + 2) - E.α := by unfold l; push_cast; ring
        rw [hl]
        exact SecantSpectrum.haar_polar m E.α hx hxy
      rw [hmean]; simp only [Global.SphericalMean.value]; ring

/-- Concrete `Global.RadialData` constructed directly from any `CenteredSolution E` with `E.α ≤ 2`. -/
def radialData (hα : E.α ≤ 2) : Global.RadialData where
  μ := S.radMu
  ν := S.radNu
  probμ := S.radMu_prob
  probν := S.radNu_prob
  atomμ := S.radMu_nullSingleton
  atomν := S.radNu_nullSingleton
  suppμ := S.radMu_supp
  suppν := S.radNu_supp
  fullμ := S.radMu_full
  fullν := S.radNu_full
  K := S.radKernel
  law := S.radLaw
  geometry := Or.inl ⟨S.radialTriangles hα⟩
  C := S.radOp
  measurable := S.radKernel_meas
  compactC := S.radOp_compact
  reprC := S.radOp_represents

/-- Concrete `Global.RadialSector` wiring the full-space linearized kernel `S.linKer`,
hyperplane reflections `S.reflectIso`, and radial dilation mode `S.dilationMode` to `S.radialData hα`. -/
def radialSector (hα : E.α ≤ 2) :
    Global.RadialSector (S.radialData hα) (E.P * E.Q) S.linKer S.reflectIso S.dilationMode := by
  let P_rad : Lp ℝ 2 S.probU →L[ℝ] Riesz.L2 S.radMu := (S.pullU.toContinuousLinearMap)†
  have hP_pull : ∀ f : Riesz.L2 S.radMu, P_rad (S.pullU f) = f := fun f => by
    apply ext_inner_right ℝ
    intro g
    dsimp only [P_rad]
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact S.pullU.inner_map_map f g
  refine Global.RadialSector.of_equations (sub_pos.mp S.ids.product_pos)
    S.dilationMode_mem_linKer S.dilationMode_radial S.dilationMode_ne_zero
    P_rad.toLinearMap (fun v => E.P • (S.radOp†) (P_rad v)) ?_ ?_ ?_
  · intro v _ hrad hXv _
    obtain ⟨f, rfl⟩ := S.ae_radial_of_radial hrad
    have hXv' : P_rad (S.pullU f) = 0 := hXv
    rw [hP_pull f] at hXv'
    rw [hXv', map_zero]
  · intro v hv hrad
    obtain ⟨f, rfl⟩ := S.ae_radial_of_radial hrad
    have hXv : P_rad (S.pullU f) = f := hP_pull f
    change P_rad (S.pullU f) = E.Q • S.radOp (E.P • (S.radOp†) (P_rad (S.pullU f)))
    rw [hXv, map_smul, smul_smul, mul_comm E.Q E.P]
    rw [S.mem_linKer_iff, ← S.pullV_radOp_adj, ← S.pullU_radOp, ← map_smul] at hv
    exact S.pullU.injective hv
  · intro _ _ _; rfl

end CenteredSolution

end ConcreteRadialSector

/-! ## Section 4: Concrete Non-Radial Nondegeneracy (Weighted & Unweighted) -/

section ConcreteNonRadialNondegeneracy

open scoped InnerProduct

variable {n : ℕ}

/-- A hyperplane `{x | ⟪e, x⟫ = 0}` has Lebesgue measure zero whenever `e ≠ 0`. -/
private lemma volume_hyperplane_zero {e : Space n} (he : e ≠ 0) :
    (volume : Measure (Space n)) {x : Space n | ⟪e, x⟫_ℝ = 0} = 0 := by
  have hsub : {x : Space n | ⟪e, x⟫_ℝ = 0} = ((ℝ ∙ e)ᗮ : Set (Space n)) := by
    ext x
    change ⟪e, x⟫_ℝ = 0 ↔ x ∈ (ℝ ∙ e)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [hsub]
  refine Measure.addHaar_submodule volume (ℝ ∙ e)ᗮ ?_
  intro htop
  have hmem : e ∈ (ℝ ∙ e)ᗮ := htop.symm ▸ Submodule.mem_top
  have h0 : ⟪e, e⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hmem
  exact he (inner_self_eq_zero.mp h0)

/-- An even integrable function on a reflection-invariant measure (giving mass 0 to the hyperplane)
has half its integral on `half e`. -/
private lemma integral_half_of_even {μ : Measure (Space n)} {e : Space n}
    (hmp : MeasurePreserving (σ e) μ μ) (hnull : μ {x : Space n | ⟪e, x⟫_ℝ = 0} = 0)
    {h : Space n → ℝ} (hi : Integrable h μ) (heven : ∀ᵐ x ∂μ, h (σ e x) = h x) :
    (∫ x in half e, h x ∂μ) = (∫ x, h x ∂μ) / 2 := by
  let S₀ : Set (Space n) := {x | ⟪e, x⟫_ℝ ≠ 0}
  have hS₀_meas : MeasurableSet S₀ :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet.compl
  let h' : Space n → ℝ := S₀.indicator h
  have hh'_ae : h' =ᵐ[μ] h := by
    have hae : ∀ᵐ x ∂μ, x ∈ S₀ := by
      rw [ae_iff]
      simpa [S₀] using hnull
    exact hae.mono fun x hx => indicator_of_mem hx h
  have hh'_int : Integrable h' μ := hi.congr hh'_ae.symm
  have hsplit := OddReflection.split_integral hmp hh'_int (fun y hy => by
    have hnot : y ∉ S₀ := fun h => h hy
    exact indicator_of_notMem hnot h)
  have hfull : (∫ x, h x ∂μ) = ∫ x, h' x ∂μ := integral_congr_ae hh'_ae.symm
  have heven' : ∀ᵐ x ∂μ.restrict (half e), h' x + h' (σ e x) = 2 * h x := by
    have h1 : ∀ᵐ x ∂μ, h' (σ e x) = h (σ e x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hh'_ae
    filter_upwards [ae_restrict_of_ae hh'_ae, ae_restrict_of_ae h1, ae_restrict_of_ae heven]
      with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; ring
  rw [hfull, hsplit, integral_congr_ae heven', integral_const_mul]
  ring

/-- Folding an odd integrable function on a reflection-invariant measure (giving mass 0 to the
hyperplane) onto `half e`. -/
private lemma integral_odd_fold {μ : Measure (Space n)} {e : Space n}
    (hmp : MeasurePreserving (σ e) μ μ) (hnull : μ {x : Space n | ⟪e, x⟫_ℝ = 0} = 0)
    {k : Space n → ℝ} {f : Space n → ℝ}
    (hi : Integrable (fun y => k y * f y) μ) (hodd : ∀ᵐ y ∂μ, f (σ e y) = -f y) :
    (∫ y, k y * f y ∂μ) = ∫ y in half e, (k y - k (σ e y)) * f y ∂μ := by
  let S₀ : Set (Space n) := {y | ⟪e, y⟫_ℝ ≠ 0}
  let g : Space n → ℝ := S₀.indicator (fun y => k y * f y)
  have hg_ae : g =ᵐ[μ] fun y => k y * f y := by
    have hae : ∀ᵐ y ∂μ, y ∈ S₀ := by rw [ae_iff]; simpa [S₀] using hnull
    exact hae.mono fun y hy => indicator_of_mem hy _
  have hsplit := OddReflection.split_integral hmp (hi.congr hg_ae.symm) (fun y hy => by
    have hnot : y ∉ S₀ := fun h => h hy
    exact indicator_of_notMem hnot _)
  rw [integral_congr_ae hg_ae.symm, hsplit]
  refine integral_congr_ae ?_
  have hg_comp : ∀ᵐ y ∂μ, g (σ e y) = k (σ e y) * f (σ e y) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hg_ae
  filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_of_ae hg_comp, ae_restrict_of_ae hodd]
    with y hy1 hy2 hy3
  rw [hy1, hy2, hy3]; ring

namespace CenteredSolution

variable {E : Exponents n} (S : CenteredSolution E)

lemma probU_hyperplane_zero {e : Space n} (he : e ≠ 0) :
    S.probU {x : Space n | ⟪e, x⟫_ℝ = 0} = 0 :=
  S.probU_ac (volume_hyperplane_zero he)

lemma probV_hyperplane_zero {e : Space n} (he : e ≠ 0) :
    S.probV {y : Space n | ⟪e, y⟫_ℝ = 0} = 0 :=
  S.probV_ac (volume_hyperplane_zero he)

lemma probU_half_ne_zero {e : Space n} (he : e ≠ 0) : S.probU (half e) ≠ 0 := by
  have := S.probU_openPos
  have hopen : IsOpen (half e) := isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hne : (half e).Nonempty := ⟨e, by
    change 0 < ⟪e, e⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr he)⟩
  exact (hopen.measure_pos S.probU hne).ne'

lemma probV_half_ne_zero {e : Space n} (he : e ≠ 0) : S.probV (half e) ≠ 0 := by
  rw [← S.swap_probU]; exact S.swap.probU_half_ne_zero he

/-- An odd `L²(S.probU)` vector that vanishes a.e. on `half e` is zero. -/
lemma ae_zero_of_odd_half_zero {e : Space n} (he : e ≠ 0) {v : Lp ℝ 2 S.probU}
    (hodd : S.reflectIso e v = -v) (hzero : (v : Space n → ℝ) =ᵐ[S.probU.restrict (half e)] 0) :
    v = 0 := by
  have hodd_ae : ∀ᵐ x ∂S.probU, v (σ e x) = -v x := by
    filter_upwards [S.reflectIso_ae e v, Lp.coeFn_neg v] with x hx1 hx2
    rw [hodd] at hx1
    exact hx1.symm.trans hx2
  have hsq_even : ∀ᵐ x ∂S.probU, v (σ e x) ^ 2 = v x ^ 2 :=
    hodd_ae.mono fun x hx => by rw [hx, neg_sq]
  have hsq_int : Integrable (fun x => v x ^ 2) S.probU := by
    have := (Lp.memLp v).integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hhalf := integral_half_of_even (S.mp_reflectU e) (S.probU_hyperplane_zero he) hsq_int hsq_even
  have hhalf0 : (∫ x in half e, v x ^ 2 ∂S.probU) = 0 := by
    refine integral_eq_zero_of_ae (hzero.mono fun x hx => ?_)
    have hx' : v x = 0 := hx
    simp [hx']
  have hfull0 : (∫ x, v x ^ 2 ∂S.probU) = 0 := by linarith
  have hnorm0 : ‖v‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans hfull0
    rw [RCLike.inner_apply, conj_trivial, sq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

/-- Radial source profile `W_rad r = r^{-γ} * V(r • pole)^Q`. -/
def sourceRad (r : ℝ) : ℝ := r ^ (-E.γ) * S.V (r • S.pole) ^ E.Q

lemma sourceRad_pos {r : ℝ} (hr : 0 < r) : 0 < S.sourceRad r := by
  unfold sourceRad
  have hx : r • S.pole ≠ 0 := by
    intro h0; have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one, norm_zero] at this
    exact hr.ne' this
  exact mul_pos (rpow_pos_of_pos hr _) (rpow_pos_of_pos (S.regV.pos _ hx) _)

lemma sourceRad_eq_source {y : Space n} (_hy : y ≠ 0) :
    MovingPlanes.source E.γ E.Q S.V y = S.sourceRad ‖y‖ := by
  unfold MovingPlanes.source sourceRad
  have hnorm : ‖y‖ = ‖‖y‖ • S.pole‖ := by simp [norm_smul, S.pole_norm]
  rw [S.physV.2.1.1 hnorm]

lemma sourceRad_strictAnti : StrictAntiOn S.sourceRad (Ioi 0) := by
  intro r hr s hs hrs
  have hr0 : 0 < r := hr
  have hs0 : 0 < s := hs
  have hV_anti : S.V (s • S.pole) < S.V (r • S.pole) := by
    have hnorm : ‖r • S.pole‖ < ‖s • S.pole‖ := by
      simp [norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hs0.le, S.pole_norm, hrs]
    have hr_ne : r • S.pole ≠ 0 := norm_pos_iff.mp (by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, S.pole_norm, mul_one]; exact hr0)
    exact S.physV.2.1.2 (r • S.pole) (s • S.pole) hr_ne hnorm
  have hVs_pos : 0 < S.V (s • S.pole) := S.regV.pos _ (by
    intro h0; have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hs0.le, S.pole_norm, mul_one, norm_zero] at this
    exact hs0.ne' this)
  have h1 : s ^ (-E.γ) ≤ r ^ (-E.γ) := rpow_le_rpow_of_nonpos hr0 hrs.le (neg_nonpos.mpr E.admissible.right)
  have h2 : S.V (s • S.pole) ^ E.Q < S.V (r • S.pole) ^ E.Q :=
    rpow_lt_rpow hVs_pos.le hV_anti S.ids.Q_pos
  unfold sourceRad
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (rpow_pos_of_pos hVs_pos _).le (rpow_pos_of_pos hr0 _)

lemma sourceRad_contDiffOn : ContDiffOn ℝ 1 S.sourceRad (Ioi 0) := by
  have hV_cd : ContDiffOn ℝ 1 (fun r : ℝ => S.V (r • S.pole)) (Ioi 0) := by
    have hline : ContDiffOn ℝ 1 (fun r : ℝ => r • S.pole) (Ioi 0) :=
      (contDiff_id.smul contDiff_const).contDiffOn
    refine S.physV.2.2.2.1.comp hline (fun r hr => ?_)
    intro h0
    have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg (show 0 < r from hr).le, S.pole_norm, mul_one, norm_zero] at this
    exact (show 0 < r from hr).ne' this
  have h1 : ContDiffOn ℝ 1 (fun r : ℝ => r ^ (-E.γ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun r hr => (show 0 < r from hr).ne'
  have h2 : ContDiffOn ℝ 1 (fun r : ℝ => S.V (r • S.pole) ^ E.Q) (Ioi 0) :=
    hV_cd.rpow_const_of_ne fun r hr => by
      have hx : r • S.pole ≠ 0 := by
        intro h0; have := congrArg norm h0
        rw [norm_smul, Real.norm_of_nonneg (show 0 < r from hr).le, S.pole_norm, mul_one, norm_zero] at this
        exact (show 0 < r from hr).ne' this
      exact (S.regV.pos _ hx).ne'
  exact h1.mul h2

lemma sourceRad_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      |deriv S.sourceRad r| ≤ C * S.sourceRad r / r := by
  obtain ⟨_, Lv, hLv, hbv⟩ := S.logBound
  have hb_pos : 0 < E.b := by linarith [S.ids.B_pos, E.admissible.right]
  have hC_nn : 0 ≤ E.γ + E.Q * (E.b + Lv) := by
    have := E.admissible.right; have := S.ids.Q_pos; positivity
  refine ⟨E.γ + E.Q * (E.b + Lv), hC_nn, fun r hr => ?_⟩
  have hVr : 0 < S.V (r • S.pole) := S.regV.pos _ (by
    intro h0; have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg hr.le, S.pole_norm, mul_one, norm_zero] at this
    exact hr.ne' this)
  -- Express `S.V (r • pole)` via `S.vLog (log r) = r^b * S.V (r • pole)`
  have hV_eq : ∀ s > 0, S.V (s • S.pole) = s ^ (-E.b) * S.vLog (Real.log s) := fun s hs => by
    unfold vLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    have hexp : Real.exp (E.b * Real.log s) = s ^ E.b := by rw [Real.rpow_def_of_pos hs, mul_comm]
    rw [Real.exp_log hs, hexp, ← mul_assoc, ← rpow_add hs, neg_add_cancel, rpow_zero, one_mul]
  have hW_eq : ∀ s > 0, S.sourceRad s = s ^ (-E.γ - E.b * E.Q) * S.vLog (Real.log s) ^ E.Q := fun s hs => by
    unfold sourceRad
    rw [hV_eq s hs, mul_rpow (rpow_pos_of_pos hs _).le (S.vLog_pos _).le, ← mul_assoc,
      ← rpow_mul hs.le, ← rpow_add hs]
    congr 2; ring
  have hhd1 : HasDerivAt (fun s => s ^ (-E.γ - E.b * E.Q))
      ((-E.γ - E.b * E.Q) * r ^ (-E.γ - E.b * E.Q - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hhd_log : HasDerivAt (fun s => S.vLog (Real.log s))
      (deriv S.vLog (Real.log r) * r⁻¹) r :=
    ((S.vLog_contDiff.differentiable one_ne_zero (Real.log r)).hasDerivAt).comp r (Real.hasDerivAt_log hr.ne')
  have hhd2 : HasDerivAt (fun s => S.vLog (Real.log s) ^ E.Q)
      (E.Q * S.vLog (Real.log r) ^ (E.Q - 1) * (deriv S.vLog (Real.log r) * r⁻¹)) r := by
    have h := hhd_log.rpow_const (p := E.Q) (Or.inl (S.vLog_pos _).ne')
    convert h using 1; ring
  have hhdW : HasDerivAt S.sourceRad
      (((-E.γ - E.b * E.Q) * r ^ (-E.γ - E.b * E.Q - 1)) * S.vLog (Real.log r) ^ E.Q +
        r ^ (-E.γ - E.b * E.Q) * (E.Q * S.vLog (Real.log r) ^ (E.Q - 1) * (deriv S.vLog (Real.log r) * r⁻¹))) r := by
    refine (hhd1.mul hhd2).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hW_eq s hs
  rw [hhdW.deriv]
  have hterm : ((-E.γ - E.b * E.Q) * r ^ (-E.γ - E.b * E.Q - 1)) * S.vLog (Real.log r) ^ E.Q +
      r ^ (-E.γ - E.b * E.Q) * (E.Q * S.vLog (Real.log r) ^ (E.Q - 1) * (deriv S.vLog (Real.log r) * r⁻¹)) =
      ((-E.γ - E.b * E.Q) + E.Q * (deriv S.vLog (Real.log r) / S.vLog (Real.log r))) * (S.sourceRad r / r) := by
    rw [hW_eq r hr, rpow_sub_one hr.ne', rpow_sub_one (S.vLog_pos (Real.log r)).ne']
    field_simp [hr.ne', (S.vLog_pos (Real.log r)).ne']
  rw [hterm, abs_mul, abs_of_pos (div_pos (S.sourceRad_pos hr) hr), mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (div_pos (S.sourceRad_pos hr) hr).le
  have hlog_le : |deriv S.vLog (Real.log r) / S.vLog (Real.log r)| ≤ Lv := by
    rw [abs_div, abs_of_pos (S.vLog_pos _), div_le_iff₀ (S.vLog_pos _)]
    exact hbv (Real.log r)
  calc |(-E.γ - E.b * E.Q) + E.Q * (deriv S.vLog (Real.log r) / S.vLog (Real.log r))|
      ≤ |-E.γ - E.b * E.Q| + |E.Q * (deriv S.vLog (Real.log r) / S.vLog (Real.log r))| := abs_add_le _ _
    _ = (E.γ + E.b * E.Q) + E.Q * |deriv S.vLog (Real.log r) / S.vLog (Real.log r)| := by
        rw [abs_mul, abs_of_pos S.ids.Q_pos,
          show -E.γ - E.b * E.Q = -(E.γ + E.b * E.Q) by ring, abs_neg,
          abs_of_nonneg (by have := E.admissible.right; have := S.ids.Q_pos; positivity)]
    _ ≤ (E.γ + E.b * E.Q) + E.Q * Lv := by have := S.ids.Q_pos; gcongr
    _ = E.γ + E.Q * (E.b + Lv) := by ring

/-- Pointwise differentiation of the radial weighted potential `X_pot = T_α (r^{-γ} V^Q)` on the
open half-space `half e`, valid for BOTH unweighted (`β = γ = 0`) and weighted (`0 < β + γ`) solutions! -/
theorem weighted_potential_deriv {e : Space n} (he : e ≠ 0) {x : Space n} (hx : x ∈ half e) :
    IntegrableOn (fun y => difference S.l e x y *
        translation (deriv S.sourceRad) e y) (half e) volume ∧
      -deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) 0 =
        ∫ y in half e, difference S.l e x y *
          translation (deriv S.sourceRad) e y ∂volume := by
  have := S.neZero
  have hx0 : x ≠ 0 := by intro h; simp [h, half] at hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hen : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hl : 0 < S.l := S.l_pos
  have hln : S.l < n := S.l_lt_n
  obtain ⟨Cw, hCw0, hCw⟩ := S.sourceRad_deriv_bound
  -- Integrability of `source` against `riesz l x` (from `S.rowU x hx0`)
  have hXpos : 0 < MovingPlanes.X S.l E.γ E.Q S.V x := by
    have h1 := S.rowU x hx0
    have hux := S.regU.pos x hx0
    have hnorm : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos hxn _
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnorm.le hle).not_gt (h1 ▸ hux)
  have hrow_int : Integrable (fun y => riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y) volume := by
    by_contra hni
    exact hXpos.ne' (integral_undef hni)
  -- `source` is integrable on `ball 0 (‖x‖ / 2)`
  have hsrc_ball : IntegrableOn (MovingPlanes.source E.γ E.Q S.V) (ball (0 : Space n) (‖x‖ / 2)) volume := by
    have hmeas : AEStronglyMeasurable (MovingPlanes.source E.γ E.Q S.V) (volume.restrict (ball 0 (‖x‖ / 2))) := by
      have hV := S.regV.meas
      unfold MovingPlanes.source
      exact (by fun_prop : Measurable (fun y : Space n => ‖y‖ ^ (-E.γ) * S.V y ^ E.Q)).aestronglyMeasurable.restrict
    refine ((hrow_int.integrableOn (s := ball 0 (‖x‖ / 2))).const_mul ((2 * ‖x‖) ^ S.l)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne 0)]
      with y hy hy0
    have hWnn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y := by
      rw [S.sourceRad_eq_source hy0]; exact (S.sourceRad_pos (norm_pos_iff.mpr hy0)).le
    rw [Real.norm_of_nonneg hWnn]
    have hdist_le : ‖x - y‖ ≤ 2 * ‖x‖ := by
      have hyb : ‖y‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * ‖x‖ := by linarith
    have hdist_pos : 0 < ‖x - y‖ := by
      have hyb : ‖y‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hy
      have : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      linarith
    have hker : (2 * ‖x‖) ^ (-S.l) ≤ riesz S.l x y :=
      rpow_le_rpow_of_nonpos hdist_pos hdist_le (neg_nonpos.mpr hl.le)
    calc MovingPlanes.source E.γ E.Q S.V y
        = (2 * ‖x‖) ^ S.l * ((2 * ‖x‖) ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V y) := by
          rw [← mul_assoc, ← rpow_add (by positivity), add_neg_cancel, rpow_zero, one_mul]
      _ ≤ (2 * ‖x‖) ^ S.l * (riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hker hWnn) (rpow_pos_of_pos (by positivity) _).le
  -- Window comparison on `sourceRad`: for `r₁ / 2 ≤ r₂ ≤ 2 * r₁`, `sourceRad r₂ ≤ C_win * sourceRad r₁`
  obtain ⟨Aw, hAw, hwinV, _⟩ := S.radial_row_v.1
  have hwinW : ∃ Cw2 > (0 : ℝ), ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      r₁ / 2 ≤ r₂ → r₂ ≤ 2 * r₁ → S.sourceRad r₂ ≤ Cw2 * S.sourceRad r₁ := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h1 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    let Cw2 : ℝ := 2 ^ (E.γ + E.b * E.Q) * (Aw + 1) ^ E.Q
    refine ⟨Cw2, by positivity, fun r₁ r₂ hr₁ hr₂ hlo hhi => ?_⟩
    have hV_eq : ∀ s > 0, S.sourceRad s = s ^ (-E.γ - E.b * E.Q) * S.vLog (Real.log s) ^ E.Q := fun s hs => by
      unfold sourceRad vLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
      have hexp : Real.exp (E.b * Real.log s) = s ^ E.b := by rw [Real.rpow_def_of_pos hs, mul_comm]
      rw [Real.exp_log hs, hexp, mul_rpow (rpow_pos_of_pos hs _).le
        (S.regV.pos _ (by
          intro h0; have := congrArg norm h0
          rw [norm_smul, Real.norm_of_nonneg hs.le, S.pole_norm, mul_one, norm_zero] at this
          exact hs.ne' this)).le, ← mul_assoc, ← rpow_mul hs.le, ← rpow_add hs]
      congr 2; ring
    have hdist_log : dist (Real.log r₁) (Real.log r₂) ≤ 1 := by
      rw [Real.dist_eq, ← Real.log_div hr₁.ne' hr₂.ne', abs_le]
      constructor
      · have h1 : (2 : ℝ)⁻¹ ≤ r₁ / r₂ := by rw [le_div_iff₀ hr₂]; linarith
        calc (-1 : ℝ) ≤ -Real.log 2 := by linarith
          _ = Real.log (2 : ℝ)⁻¹ := (Real.log_inv 2).symm
          _ ≤ Real.log (r₁ / r₂) := Real.log_le_log (by positivity) h1
      · have h1 : r₁ / r₂ ≤ 2 := by rw [div_le_iff₀ hr₂]; linarith
        exact (Real.log_le_log (div_pos hr₁ hr₂) h1).trans hlog2
    have hv_le : S.vLog (Real.log r₂) ≤ (Aw + 1) * S.vLog (Real.log r₁) :=
      (hwinV (Real.log r₁) (Real.log r₂) hdist_log).trans (by linarith [S.vLog_pos (Real.log r₁)])
    have hpow_le : r₂ ^ (-E.γ - E.b * E.Q) ≤ 2 ^ (E.γ + E.b * E.Q) * r₁ ^ (-E.γ - E.b * E.Q) := by
      have h1 : (r₁ / 2) ^ (-E.γ - E.b * E.Q) = 2 ^ (E.γ + E.b * E.Q) * r₁ ^ (-E.γ - E.b * E.Q) := by
        rw [div_rpow hr₁.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num),
          show -(-E.γ - E.b * E.Q) = E.γ + E.b * E.Q by ring, mul_comm]
      rw [← h1]
      have hb_pos : 0 < E.b := by linarith [S.ids.B_pos, E.admissible.right]
      exact rpow_le_rpow_of_nonpos (half_pos hr₁) hlo
        (by have := E.admissible.right; have := S.ids.Q_pos; nlinarith)
    rw [hV_eq r₁ hr₁, hV_eq r₂ hr₂]
    calc r₂ ^ (-E.γ - E.b * E.Q) * S.vLog (Real.log r₂) ^ E.Q
        ≤ (2 ^ (E.γ + E.b * E.Q) * r₁ ^ (-E.γ - E.b * E.Q)) *
            (((Aw + 1) * S.vLog (Real.log r₁)) ^ E.Q) :=
          mul_le_mul hpow_le (rpow_le_rpow (S.vLog_pos _).le hv_le S.ids.Q_pos.le)
            (rpow_pos_of_pos (S.vLog_pos _) _).le
            (mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos hr₁ _)).le
      _ = Cw2 * (r₁ ^ (-E.γ - E.b * E.Q) * S.vLog (Real.log r₁) ^ E.Q) := by
          rw [mul_rpow (by linarith) (S.vLog_pos _).le]; unfold Cw2; ring
  obtain ⟨Cw2, hCw2_pos, hCw2⟩ := hwinW
  -- For any `0 < ε < ‖x‖ / 4`, split `X_pot (x + t • e) = pot l W_ε (x + t • e) + R_ε (x + t • e)`
  have hstep : ∀ ε : ℝ, 0 < ε → ε < ‖x‖ / 4 →
      IntegrableOn (fun y => difference S.l e x y * translation (deriv S.sourceRad) e y)
        (half e ∩ {y : Space n | ε < ‖y‖}) volume ∧
      |-deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) 0 -
          ∫ y in half e ∩ {y : Space n | ε < ‖y‖},
            difference S.l e x y * translation (deriv S.sourceRad) e y ∂volume| ≤
        (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) *
          ∫ y in ball (0 : Space n) ε, MovingPlanes.source E.γ E.Q S.V y := by
    intro ε hε hεx
    let Wε : Space n → ℝ := fun y => S.sourceRad (max ‖y‖ ε)
    have hWε_le : ∀ y : Space n, y ≠ 0 → Wε y ≤ MovingPlanes.source E.γ E.Q S.V y := fun y hy => by
      rw [S.sourceRad_eq_source hy]
      dsimp only [Wε]
      rcases le_total ‖y‖ ε with hle | hle
      · rw [max_eq_right hle]
        exact S.sourceRad_strictAnti.antitoneOn (norm_pos_iff.mpr hy) hε hle
      · rw [max_eq_left hle]
    have hWε_eq : ∀ y : Space n, ε ≤ ‖y‖ → Wε y = MovingPlanes.source E.γ E.Q S.V y := fun y hy => by
      have hy0 : y ≠ 0 := norm_pos_iff.mp (hε.trans_le hy)
      rw [S.sourceRad_eq_source hy0]
      simp [Wε, max_eq_left hy]
    have hWε_pos : ∀ y, 0 < Wε y := fun y => S.sourceRad_pos (hε.trans_le (le_max_right _ _))
    have hWε_cont : Continuous Wε :=
      S.sourceRad_contDiffOn.continuousOn.comp_continuous (continuous_norm.max continuous_const)
        (fun y => hε.trans_le (le_max_right _ _))
    -- Radial derivative bound for `Wε`: globally Lipschitz on `Space n`, and `|∂_e Wε| ≤ C * W`
    have hWε_rad_lip : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
        |S.sourceRad (max r₁ ε) - S.sourceRad (max r₂ ε)| ≤
          (Cw * S.sourceRad ε / ε) * |r₁ - r₂| := by
      intro r₁ r₂ _ _
      let a := max r₁ ε
      let b := max r₂ ε
      have ha : ε ≤ a := le_max_right _ _
      have hb : ε ≤ b := le_max_right _ _
      have hconv : Convex ℝ (Ici ε) := convex_Ici ε
      have hbound : ∀ r ∈ Ici ε, ‖deriv S.sourceRad r‖ ≤ Cw * S.sourceRad ε / ε := fun r hr => by
        have hr0 : 0 < r := hε.trans_le hr
        rw [Real.norm_eq_abs]
        calc |deriv S.sourceRad r|
            ≤ Cw * S.sourceRad r / r := hCw r hr0
          _ ≤ Cw * S.sourceRad ε / ε := by
              have hleW : S.sourceRad r ≤ S.sourceRad ε :=
                S.sourceRad_strictAnti.antitoneOn hε hr0 hr
              exact div_le_div₀ (mul_nonneg hCw0 (S.sourceRad_pos hε).le)
                (mul_le_mul_of_nonneg_left hleW hCw0) hε hr
      have hmvt := hconv.norm_image_sub_le_of_norm_deriv_le
        (fun r hr => (S.sourceRad_contDiffOn.differentiableOn one_ne_zero r
          (hε.trans_le hr)).differentiableAt (isOpen_Ioi.mem_nhds (hε.trans_le hr)))
        hbound hb ha
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hmax_lip : |a - b| ≤ |r₁ - r₂| := by
        dsimp only [a, b]
        rcases le_total r₁ ε with h1 | h1 <;> rcases le_total r₂ ε with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2]
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h1, max_eq_left h2]
      have hWε_pos0 : 0 < S.sourceRad ε := S.sourceRad_pos hε
      exact hmvt.trans (mul_le_mul_of_nonneg_left hmax_lip (by positivity))
    -- Wait: let `δ := ‖x‖ / (8 * ‖e‖) > 0`; differentiate `pot S.l Wε (x + s • e)` AND `Rε (x + s • e)` at `s = 0`!
    let δ : ℝ := ‖x‖ / (8 * ‖e‖)
    have hδ : 0 < δ := by unfold δ; positivity
    -- Part 1: Differentiate `Rε (s) := ∫ y in ball 0 ε, riesz S.l (x + s • e) y * (source y - Wε y)` at `s = 0`
    let Rε : ℝ → ℝ := fun s =>
      ∫ y in ball (0 : Space n) ε, riesz S.l (x + s • e) y * (MovingPlanes.source E.γ E.Q S.V y - Wε y)
    have hRε_deriv : HasDerivAt Rε
        (∫ y in ball (0 : Space n) ε,
          (fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x - y) e) *
            (MovingPlanes.source E.γ E.Q S.V y - Wε y)) 0 := by
      let F : ℝ → Space n → ℝ := fun s y =>
        riesz S.l (x + s • e) y * (MovingPlanes.source E.γ E.Q S.V y - Wε y)
      let F' : ℝ → Space n → ℝ := fun s y =>
        (fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x + s • e - y) e) *
          (MovingPlanes.source E.γ E.Q S.V y - Wε y)
      have hdist_low : ∀ s ∈ ball (0 : ℝ) δ, ∀ y ∈ ball (0 : Space n) ε,
          ‖x‖ / 2 ≤ ‖x + s • e - y‖ := fun s hs y hy => by
        have hs' : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hy' : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
        have hse : ‖s • e‖ < ‖x‖ / 8 := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |s| * ‖e‖ < δ * ‖e‖ := mul_lt_mul_of_pos_right hs' hen
            _ = ‖x‖ / 8 := by unfold δ; field_simp [hen.ne']
        have h1 : ‖x‖ - ‖s • e - y‖ ≤ ‖x + (s • e - y)‖ := by
          have h := norm_sub_norm_le x (-(s • e - y))
          rwa [sub_neg_eq_add, norm_neg] at h
        have h2 : ‖s • e - y‖ ≤ ‖s • e‖ + ‖y‖ := norm_sub_le _ _
        have h3 : x + s • e - y = x + (s • e - y) := by abel
        rw [h3]; linarith
      have hdiff_src_int : IntegrableOn (fun y => MovingPlanes.source E.γ E.Q S.V y - Wε y)
          (ball (0 : Space n) ε) volume := by
        have hsub : ball (0 : Space n) ε ⊆ ball (0 : Space n) (‖x‖ / 2) :=
          Metric.ball_subset_ball (by linarith)
        exact (hsrc_ball.mono_set hsub).sub (hWε_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) ε) |>.mono_set ball_subset_closedBall)
      have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (ball 0 ε)) :=
        Eventually.of_forall fun s => by
          have hm1 : Measurable (fun y : Space n => riesz S.l (x + s • e) y) := by unfold riesz; fun_prop
          exact hm1.aestronglyMeasurable.mul hdiff_src_int.1
      have hF_int0 : Integrable (F 0) (volume.restrict (ball 0 ε)) := by
        refine hdiff_src_int.bdd_mul (c := (‖x‖ / 2) ^ (-S.l))
          (by unfold riesz; exact (by fun_prop : Measurable (fun y : Space n => ‖x + (0 : ℝ) • e - y‖ ^ (-S.l))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hd := hdist_low 0 (Metric.mem_ball_self hδ) y hy
        unfold riesz
        rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
        exact rpow_le_rpow_of_nonpos (by positivity) hd (neg_nonpos.mpr hl.le)
      have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (ball 0 ε)) := by
        have hm1 : Measurable (fun y : Space n =>
            fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x + (0 : ℝ) • e - y)) :=
          (measurable_fderiv ℝ _).comp (by fun_prop)
        have hc : Continuous (fun L : Space n →L[ℝ] ℝ => L e) := ContinuousLinearMap.apply ℝ ℝ e |>.continuous
        exact (hc.measurable.comp hm1).aestronglyMeasurable.mul hdiff_src_int.1
      let bnd : Space n → ℝ := fun y =>
        (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) * MovingPlanes.source E.γ E.Q S.V y
      have hbnd_int : Integrable bnd (volume.restrict (ball 0 ε)) :=
        (hsrc_ball.mono_set (Metric.ball_subset_ball (by linarith))).const_mul _
      have hdom : ∀ᵐ y ∂volume.restrict (ball 0 ε), ∀ s ∈ ball (0 : ℝ) δ, ‖F' s y‖ ≤ bnd y := by
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne 0)] with y hy hy0 s hs
        have hd := hdist_low s hs y hy
        have hne : x + s • e - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖x‖ / 2).trans_le hd)
        have hWnn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y - Wε y := sub_nonneg.mpr (hWε_le y hy0)
        have hWle : MovingPlanes.source E.γ E.Q S.V y - Wε y ≤ MovingPlanes.source E.γ E.Q S.V y :=
          sub_le_self _ (hWε_pos y).le
        dsimp only [F', bnd]
        rw [norm_mul, Real.norm_of_nonneg hWnn]
        have hfbd : ‖fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x + s • e - y) e‖ ≤
            S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [Scout3.norm_fderiv_norm_rpow_of_ne (-S.l) hne, abs_neg, abs_of_pos hl]
          have hpow := rpow_le_rpow_of_nonpos (by positivity) hd (show -S.l - 1 ≤ 0 by linarith)
          calc S.l * ‖x + s • e - y‖ ^ (-S.l - 1) * ‖e‖
              = S.l * ‖e‖ * ‖x + s • e - y‖ ^ (-S.l - 1) := by ring
            _ ≤ S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg hl.le hen.le)
        exact mul_le_mul hfbd hWle hWnn (by positivity)
      have hderiv_pt : ∀ᵐ y ∂volume.restrict (ball 0 ε), ∀ s ∈ ball (0 : ℝ) δ,
          HasDerivAt (fun t => F t y) (F' s y) s := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy s hs
        have hd := hdist_low s hs y hy
        have hne : x + s • e - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖x‖ / 2).trans_le hd)
        have h1 : HasDerivAt (fun t : ℝ => x + t • e - y) e s := by
          have h := ((hasDerivAt_const s x).add ((hasDerivAt_id' s).smul_const e)).sub (hasDerivAt_const s y)
          rw [zero_add, one_smul, sub_zero] at h
          exact h
        have h2 := (Scout3.hasFDerivAt_norm_rpow_of_ne (-S.l) hne).differentiableAt.hasFDerivAt
        have h3 := h2.comp_hasDerivAt s h1
        exact h3.mul_const (MovingPlanes.source E.γ E.Q S.V y - Wε y)
      have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
        hF_meas hF_int0 hF'_meas hdom hbnd_int hderiv_pt).2
      simpa only [F', zero_smul, add_zero] using hres
    have hRε_bound : |deriv Rε 0| ≤ (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) *
        ∫ y in ball (0 : Space n) ε, MovingPlanes.source E.γ E.Q S.V y := by
      rw [hRε_deriv.deriv, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      have hsub : ball (0 : Space n) ε ⊆ ball (0 : Space n) (‖x‖ / 2) :=
        Metric.ball_subset_ball (by linarith)
      have hdom0 : Integrable (fun y => ‖fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x - y) e *
          (MovingPlanes.source E.γ E.Q S.V y - Wε y)‖) (volume.restrict (ball 0 ε)) := by
        have h1 : Integrable (fun y => (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) *
            MovingPlanes.source E.γ E.Q S.V y) (volume.restrict (ball 0 ε)) :=
          (hsrc_ball.mono_set hsub).const_mul _
        have hmeas : AEStronglyMeasurable (fun y =>
            fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x - y) e *
              (MovingPlanes.source E.γ E.Q S.V y - Wε y)) (volume.restrict (ball 0 ε)) := by
          have hm1 : Measurable (fun y : Space n =>
              fderiv ℝ (fun v : Space n => ‖v‖ ^ (-S.l)) (x - y)) :=
            (measurable_fderiv ℝ _).comp (by fun_prop)
          have hc : Continuous (fun L : Space n →L[ℝ] ℝ => L e) := ContinuousLinearMap.apply ℝ ℝ e |>.continuous
          have hdiff_src_int : IntegrableOn (fun y => MovingPlanes.source E.γ E.Q S.V y - Wε y)
              (ball (0 : Space n) ε) volume :=
            (hsrc_ball.mono_set hsub).sub
              (hWε_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space n) ε) |>.mono_set ball_subset_closedBall)
          exact (hc.measurable.comp hm1).aestronglyMeasurable.mul hdiff_src_int.1
        refine (h1.mono' hmeas.norm ?_)
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne 0)] with y hy hy0
        have hy' : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
        have hd : ‖x‖ / 2 ≤ ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
        have hne : x - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖x‖ / 2).trans_le hd)
        have hWnn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y - Wε y := sub_nonneg.mpr (hWε_le y hy0)
        rw [norm_norm, norm_mul, Real.norm_of_nonneg hWnn]
        refine mul_le_mul ?_ (sub_le_self _ (hWε_pos y).le) hWnn (by positivity)
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [Scout3.norm_fderiv_norm_rpow_of_ne (-S.l) hne, abs_neg, abs_of_pos hl]
        have hpow := rpow_le_rpow_of_nonpos (by positivity) hd (show -S.l - 1 ≤ 0 by linarith)
        calc S.l * ‖x - y‖ ^ (-S.l - 1) * ‖e‖ = S.l * ‖e‖ * ‖x - y‖ ^ (-S.l - 1) := by ring
          _ ≤ S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hl.le hen.le)
      refine integral_mono_ae hdom0 ((hsrc_ball.mono_set hsub).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne 0)] with y hy hy0
      have hy' : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
      have hd : ‖x‖ / 2 ≤ ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
      have hne : x - y ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < ‖x‖ / 2).trans_le hd)
      have hWnn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y - Wε y := sub_nonneg.mpr (hWε_le y hy0)
      rw [norm_mul, Real.norm_of_nonneg hWnn]
      refine mul_le_mul ?_ (sub_le_self _ (hWε_pos y).le) hWnn (by positivity)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [Scout3.norm_fderiv_norm_rpow_of_ne (-S.l) hne, abs_neg, abs_of_pos hl]
      have hpow := rpow_le_rpow_of_nonpos (by positivity) hd (show -S.l - 1 ≤ 0 by linarith)
      calc S.l * ‖x - y‖ ^ (-S.l - 1) * ‖e‖ = S.l * ‖e‖ * ‖x - y‖ ^ (-S.l - 1) := by ring
        _ ≤ S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hl.le hen.le)
    -- Part 2: Differentiate `Pε (s) := ∫ z, ‖z‖^(-l) * Wε (x + s • e - z)` at `s = 0` via `hasDerivAt_integral_of_dominated_loc_of_lip`!
    let Pε : ℝ → ℝ := fun s => ∫ z, ‖z‖ ^ (-S.l) * Wε (x + s • e - z)
    let R₀ : ℝ := 2 * (‖x‖ + δ * ‖e‖ + 1)
    have hR₀ : 0 < R₀ := by unfold R₀; positivity
    -- Local Lipschitz bound on `s ↦ ‖z‖^(-l) * Wε (x + s • e - z)` for `s ∈ ball 0 δ`:
    -- on `‖z‖ < R₀`, `Wε` is globally `(Cw * sourceRad ε / ε)`-Lipschitz;
    -- on `‖z‖ ≥ R₀`, `‖x + s • e - z‖ ≥ ‖z‖ / 2 ≥ 1` and `‖x + s • e - z‖ ∈ [‖x - z‖ / 2, 2 * ‖x - z‖]`,
    -- so `|∂_s Wε (x + s • e - z)| ≤ Cw * ‖e‖ * W(x + s • e - z) / 1 ≤ Cw * ‖e‖ * Cw2 * W(x - z)`!
    let L_far : ℝ := Cw * ‖e‖ * Cw2
    let L_near : ℝ := (Cw * S.sourceRad ε / ε) * ‖e‖
    let bndP : Space n → ℝ := fun z =>
      (ball (0 : Space n) R₀).indicator (fun z => L_near * ‖z‖ ^ (-S.l)) z +
        L_far * (‖z‖ ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V (x - z))
    have hbndP_int : Integrable bndP volume := by
      have h1 : Integrable ((ball (0 : Space n) R₀).indicator (fun z => L_near * ‖z‖ ^ (-S.l))) volume := by
        have hker1 : IntegrableOn (fun z : Space n => ‖z‖ ^ (-S.l)) (ball (0 : Space n) 1) volume := by
          have hk := ball_kernel_memLp (l := S.l) (q := 1) one_pos (by linarith)
          rw [ENNReal.ofReal_one, memLp_one_iff_integrable, integrable_indicator_iff measurableSet_ball] at hk
          exact hk
        have hker2 : IntegrableOn (fun z : Space n => ‖z‖ ^ (-S.l)) (ball (0 : Space n) R₀ \ ball (0 : Space n) 1) volume := by
          refine (integrableOn_const (C := (1 : ℝ)) (hs := (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)).mono'
            ((by fun_prop : Measurable (fun z : Space n => ‖z‖ ^ (-S.l))).aestronglyMeasurable.restrict) ?_
          filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with z hz
          have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz.2
          rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          exact (rpow_le_rpow_of_nonpos one_pos hz1 (neg_nonpos.mpr hl.le)).trans_eq (one_rpow _)
        have hkerR : IntegrableOn (fun z : Space n => ‖z‖ ^ (-S.l)) (ball (0 : Space n) R₀) volume :=
          (hker1.union hker2).mono_set fun z hz => by
            by_cases h : z ∈ ball (0 : Space n) 1
            · exact Or.inl h
            · exact Or.inr ⟨hz, h⟩
        exact IntegrableOn.integrable_indicator (hkerR.const_mul L_near) measurableSet_ball
      have h2 : Integrable (fun z => ‖z‖ ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V (x - z)) volume := by
        have hsh := (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).integrable_comp_of_integrable hrow_int
        refine hsh.congr (.of_forall fun z => ?_)
        simp [riesz]
      exact h1.add (h2.const_mul L_far)
    have hWε_lip_bound : ∀ z : Space n, z ≠ x → ∀ s₁ ∈ ball (0 : ℝ) δ, ∀ s₂ ∈ ball (0 : ℝ) δ,
        ‖‖z‖ ^ (-S.l) * Wε (x + s₁ • e - z) - ‖z‖ ^ (-S.l) * Wε (x + s₂ • e - z)‖ ≤
          bndP z * ‖s₁ - s₂‖ := by
      intro z hzx s₁ hs₁ s₂ hs₂
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),
        Real.norm_eq_abs (Wε _ - Wε _), Real.norm_eq_abs (s₁ - s₂)]
      by_cases hz : z ∈ ball (0 : Space n) R₀
      · have hlip := hWε_rad_lip ‖x + s₁ • e - z‖ ‖x + s₂ • e - z‖ (norm_nonneg _) (norm_nonneg _)
        have htri : |‖x + s₁ • e - z‖ - ‖x + s₂ • e - z‖| ≤ ‖e‖ * |s₁ - s₂| := by
          have h1 := abs_norm_sub_norm_le (x + s₁ • e - z) (x + s₂ • e - z)
          have h2 : (x + s₁ • e - z) - (x + s₂ • e - z) = (s₁ - s₂) • e := by
            rw [sub_smul]; abel
          rw [h2, norm_smul, Real.norm_eq_abs, mul_comm] at h1
          exact h1
        have hstep1 : ‖z‖ ^ (-S.l) * |Wε (x + s₁ • e - z) - Wε (x + s₂ • e - z)| ≤
            L_near * ‖z‖ ^ (-S.l) * |s₁ - s₂| := by
          calc ‖z‖ ^ (-S.l) * |Wε (x + s₁ • e - z) - Wε (x + s₂ • e - z)|
              ≤ ‖z‖ ^ (-S.l) * ((Cw * S.sourceRad ε / ε) * |‖x + s₁ • e - z‖ - ‖x + s₂ • e - z‖|) :=
                mul_le_mul_of_nonneg_left hlip (rpow_nonneg (norm_nonneg _) _)
            _ ≤ ‖z‖ ^ (-S.l) * ((Cw * S.sourceRad ε / ε) * (‖e‖ * |s₁ - s₂|)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by have := S.sourceRad_pos hε; positivity))
                  (rpow_nonneg (norm_nonneg _) _)
            _ = L_near * ‖z‖ ^ (-S.l) * |s₁ - s₂| := by unfold L_near; ring
        have h2nn : 0 ≤ L_far * (‖z‖ ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V (x - z)) := by
          have hxz : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzx)
          rw [S.sourceRad_eq_source hxz]
          have := S.sourceRad_pos (norm_pos_iff.mpr hxz)
          unfold L_far; positivity
        refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        dsimp only [bndP]
        rw [indicator_of_mem hz]; linarith
      · -- Far region `‖z‖ ≥ R₀`: for ALL `s ∈ ball 0 δ`, `‖x + s • e - z‖ ≥ 1 ≥ ε` and lies in `[‖x - z‖ / 2, 2 * ‖x - z‖]`
        have hz_ge : R₀ ≤ ‖z‖ := by simpa [mem_ball_zero_iff, not_lt] using hz
        have hδe_nn : 0 ≤ δ * ‖e‖ := by positivity
        have hxz_ge : ‖z‖ / 2 ≤ ‖x - z‖ := by
          have h1 : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z x
          unfold R₀ at hz_ge; linarith
        have hxz_le : ‖x - z‖ ≤ 2 * ‖z‖ := by
          have h1 : ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
          unfold R₀ at hz_ge; linarith
        have hseg : ∀ s ∈ ball (0 : ℝ) δ,
            ε < ‖x + s • e - z‖ ∧ 1 ≤ ‖x + s • e - z‖ ∧
              ‖x - z‖ / 2 ≤ ‖x + s • e - z‖ ∧ ‖x + s • e - z‖ ≤ 2 * ‖x - z‖ := fun s hs => by
          have hs' : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
          have hse : ‖s • e‖ ≤ δ * ‖e‖ := by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hs'.le hen.le
          have h1 : ‖z‖ - (‖x‖ + δ * ‖e‖) ≤ ‖x + s • e - z‖ := by
            have ha := norm_sub_norm_le z (x + s • e)
            rw [norm_sub_rev] at ha
            have hb : ‖x + s • e‖ ≤ ‖x‖ + ‖s • e‖ := norm_add_le x (s • e)
            linarith
          have h2 : ‖x + s • e - z‖ ≤ ‖z‖ + ‖x‖ + δ * ‖e‖ := by
            have ha := norm_sub_le (x + s • e) z
            have hb := norm_add_le x (s • e)
            linarith
          have hge1 : 1 ≤ ‖x + s • e - z‖ := by unfold R₀ at hz_ge; linarith
          have hge_eps : ε < ‖x + s • e - z‖ := by unfold R₀ at hz_ge; linarith
          have hlo : ‖x - z‖ / 2 ≤ ‖x + s • e - z‖ := by
            have ha : ‖x - z‖ - ‖s • e‖ ≤ ‖x + s • e - z‖ := by
              have := norm_sub_norm_le (x - z) (-(s • e))
              have heq : (x - z) - -(s • e) = x + s • e - z := by abel
              rw [heq, norm_neg] at this; exact this
            unfold R₀ at hz_ge; linarith
          have hhi : ‖x + s • e - z‖ ≤ 2 * ‖x - z‖ := by
            have ha : ‖x + s • e - z‖ ≤ ‖x - z‖ + ‖s • e‖ := by
              have heq : x + s • e - z = (x - z) + s • e := by abel
              rw [heq]; exact norm_add_le _ _
            unfold R₀ at hz_ge; linarith
          exact ⟨hge_eps, hge1, hlo, hhi⟩
        -- Apply MVT on `ball 0 δ` to `s ↦ Wε (x + s • e - z) = S.sourceRad ‖x + s • e - z‖`
        have hderiv_far : ∀ s ∈ ball (0 : ℝ) δ,
            HasDerivAt (fun t => Wε (x + t • e - z))
              (deriv S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ * ⟪e, x + s • e - z⟫_ℝ) s ∧
            ‖deriv S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ * ⟪e, x + s • e - z⟫_ℝ‖ ≤
              L_far * MovingPlanes.source E.γ E.Q S.V (x - z) := fun s hs => by
          have ⟨hge_eps, hge1, hlo, hhi⟩ := hseg s hs
          have hpos_v : 0 < ‖x + s • e - z‖ := zero_lt_one.trans_le hge1
          have hne : x + s • e - z ≠ 0 := norm_pos_iff.mp hpos_v
          have hhd_rad : HasDerivAt S.sourceRad (deriv S.sourceRad ‖x + s • e - z‖) ‖x + s • e - z‖ :=
            ((S.sourceRad_contDiffOn.differentiableOn one_ne_zero _ hpos_v).differentiableAt
              (isOpen_Ioi.mem_nhds hpos_v)).hasDerivAt
          have hhd_t : HasDerivAt (fun t : ℝ => S.sourceRad ‖(x + s • e - z) + (t - s) • e‖)
              (deriv S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ * ⟪e, x + s • e - z⟫_ℝ) s := by
            have h1 : HasDerivAt (fun u : ℝ => S.sourceRad ‖(x + s • e - z) + u • e‖)
                (deriv S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ * ⟪e, x + s • e - z⟫_ℝ) (s - s) := by
              rw [sub_self]; exact OddReflection.radial_deriv hne hhd_rad e
            have h2 : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
            have h3 := HasDerivAt.comp (h := fun t : ℝ => t - s) s h1 h2
            simpa only [Function.comp_def, mul_one] using h3
          have hhd : HasDerivAt (fun t => Wε (x + t • e - z))
              (deriv S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ * ⟪e, x + s • e - z⟫_ℝ) s := by
            refine hhd_t.congr_of_eventuallyEq ?_
            filter_upwards [Metric.ball_mem_nhds s (sub_pos.mpr (by simpa [Metric.mem_ball, Real.dist_eq] using hs) :
              0 < δ - |s|)] with t ht
            have ht_mem : t ∈ ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero]
              have ht' : |t - s| < δ - |s| := by simpa [Metric.mem_ball, Real.dist_eq] using ht
              calc |t| = |(t - s) + s| := by ring_nf
                _ ≤ |t - s| + |s| := abs_add_le _ _
                _ < δ := by linarith
            have heq_v : x + t • e - z = (x + s • e - z) + (t - s) • e := by
              rw [sub_smul]; abel
            have hge_t := (hseg t ht_mem).1
            rw [← heq_v]
            simp [Wε, max_eq_left hge_t.le]
          refine ⟨hhd, ?_⟩
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : 0 < ‖x + s • e - z‖)]
          have hcs : |⟪e, x + s • e - z⟫_ℝ| ≤ ‖e‖ * ‖x + s • e - z‖ := abs_real_inner_le_norm _ _
          have hxz_ne : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzx)
          have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr hxz_ne
          have hW_bd := hCw2 ‖x - z‖ ‖x + s • e - z‖ hxz_pos (by linarith) hlo hhi
          rw [S.sourceRad_eq_source hxz_ne]
          calc |deriv S.sourceRad ‖x + s • e - z‖| / ‖x + s • e - z‖ * |⟪e, x + s • e - z⟫_ℝ|
              ≤ (Cw * S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖) / ‖x + s • e - z‖ *
                  (‖e‖ * ‖x + s • e - z‖) :=
                mul_le_mul (div_le_div_of_nonneg_right (hCw _ hpos_v) hpos_v.le)
                  hcs (abs_nonneg _) (by have := S.sourceRad_pos hpos_v; positivity)
            _ = Cw * ‖e‖ * S.sourceRad ‖x + s • e - z‖ / ‖x + s • e - z‖ := by
                field_simp [(by linarith : (0 : ℝ) < ‖x + s • e - z‖).ne']
            _ ≤ Cw * ‖e‖ * S.sourceRad ‖x + s • e - z‖ :=
                div_le_self (mul_nonneg (mul_nonneg hCw0 hen.le) (S.sourceRad_pos (by linarith)).le) hge1
            _ ≤ L_far * S.sourceRad ‖x - z‖ := by
                unfold L_far
                calc Cw * ‖e‖ * S.sourceRad ‖x + s • e - z‖
                    ≤ Cw * ‖e‖ * (Cw2 * S.sourceRad ‖x - z‖) :=
                      mul_le_mul_of_nonneg_left hW_bd (mul_nonneg hCw0 hen.le)
                  _ = Cw * ‖e‖ * Cw2 * S.sourceRad ‖x - z‖ := by ring
        have hmvt := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_deriv_le
          (fun s hs => (hderiv_far s hs).1.differentiableAt)
          (fun s hs => by rw [(hderiv_far s hs).1.deriv]; exact (hderiv_far s hs).2) hs₂ hs₁
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        dsimp only [bndP]
        rw [indicator_of_notMem hz, zero_add]
        calc ‖z‖ ^ (-S.l) * |Wε (x + s₁ • e - z) - Wε (x + s₂ • e - z)|
            ≤ ‖z‖ ^ (-S.l) * (L_far * MovingPlanes.source E.γ E.Q S.V (x - z) * |s₁ - s₂|) :=
              mul_le_mul_of_nonneg_left hmvt (rpow_nonneg (norm_nonneg _) _)
          _ = L_far * (‖z‖ ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V (x - z)) * |s₁ - s₂| := by ring
    -- Apply `hasDerivAt_integral_of_dominated_loc_of_lip` to `Pε` at `s = 0`!
    let Pε_deriv_fn : Space n → ℝ := fun z =>
      ‖z‖ ^ (-S.l) * ({y : Space n | ε < ‖y‖}.indicator (fun y => -translation (deriv S.sourceRad) e y) (x - z))
    have hPε_int0 : Integrable (fun z => ‖z‖ ^ (-S.l) * Wε (x + (0 : ℝ) • e - z)) volume := by
      have hsh := (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).integrable_comp_of_integrable hrow_int
      have hm : AEStronglyMeasurable (fun z => ‖z‖ ^ (-S.l) * Wε (x + (0 : ℝ) • e - z)) volume :=
        ((by fun_prop : Measurable (fun z : Space n => ‖z‖ ^ (-S.l))).mul
          (hWε_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
      refine hsh.mono' hm ?_
      filter_upwards [(volume : Measure (Space n)).ae_ne x] with z hzx
      have hxz : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzx)
      rw [zero_smul, add_zero, Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hWε_pos _).le)]
      dsimp only [Function.comp_def, riesz]
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left (hWε_le (x - z) hxz) (rpow_nonneg (norm_nonneg _) _)
    have hPε_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (fun z => ‖z‖ ^ (-S.l) * Wε (x + s • e - z)) volume :=
      Eventually.of_forall fun s =>
        ((by fun_prop : Measurable (fun z : Space n => ‖z‖ ^ (-S.l))).mul
          (hWε_cont.measurable.comp (by fun_prop))).aestronglyMeasurable
    have hPε_deriv_pt : ∀ᵐ z ∂volume,
        HasDerivAt (fun s : ℝ => ‖z‖ ^ (-S.l) * Wε (x + s • e - z)) (Pε_deriv_fn z) (0 : ℝ) := by
      -- Only need `‖x - z‖ ≠ ε`, which holds a.e. since `volume (sphere 0 ε) = 0`!
      have hsphere : (volume : Measure (Space n)) (sphere (0 : Space n) ε) = 0 :=
        Measure.addHaar_sphere volume 0 ε
      have hne_sph : ∀ᵐ z ∂volume, ‖x - z‖ ≠ ε := by
        have h1 : ∀ᵐ y ∂(volume : Measure (Space n)), ‖y‖ ≠ ε := by
          rw [ae_iff]
          simpa [Metric.sphere, dist_zero_right] using hsphere
        exact (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).quasiMeasurePreserving.ae h1
      filter_upwards [hne_sph] with z hz_sph
      dsimp only [Pε_deriv_fn]
      rcases lt_or_gt_of_ne hz_sph with hlt | hgt
      · have hnot : x - z ∉ {y : Space n | ε < ‖y‖} := not_lt.mpr hlt.le
        rw [indicator_of_notMem hnot, mul_zero]
        have hev : (fun s : ℝ => ‖z‖ ^ (-S.l) * Wε (x + s • e - z)) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => ‖z‖ ^ (-S.l) * S.sourceRad ε := by
          have hopen : IsOpen {s : ℝ | ‖x + s • e - z‖ < ε} :=
            isOpen_lt (by fun_prop) continuous_const
          filter_upwards [hopen.mem_nhds (by simpa using hlt)] with s hs
          have hs' : ‖x + s • e - z‖ < ε := hs
          simp [Wε, max_eq_right hs'.le]
        exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
      · have hmem : x - z ∈ {y : Space n | ε < ‖y‖} := hgt
        rw [indicator_of_mem hmem]
        have hxz : x - z ≠ 0 := norm_pos_iff.mp (hε.trans hgt)
        have hhd_rad : HasDerivAt S.sourceRad (deriv S.sourceRad ‖x - z‖) ‖x - z‖ :=
          ((S.sourceRad_contDiffOn.differentiableOn one_ne_zero _ (hε.trans hgt)).differentiableAt
            (isOpen_Ioi.mem_nhds (hε.trans hgt))).hasDerivAt
        have hhd := OddReflection.radial_deriv hxz hhd_rad e
        have hev : (fun s : ℝ => Wε (x + s • e - z)) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => S.sourceRad ‖(x - z) + s • e‖ := by
          have hopen : IsOpen {s : ℝ | ε < ‖x + s • e - z‖} :=
            isOpen_lt continuous_const (by fun_prop)
          filter_upwards [hopen.mem_nhds (by simpa using hgt)] with s hs
          have hs' : ε < ‖x + s • e - z‖ := hs
          have heqv : x + s • e - z = (x - z) + s • e := by abel
          dsimp only [Wε]
          rw [max_eq_left hs'.le, heqv]
        have hhd' := (hhd.congr_of_eventuallyEq hev).const_mul (‖z‖ ^ (-S.l))
        have hval : ‖z‖ ^ (-S.l) * (deriv S.sourceRad ‖x - z‖ / ‖x - z‖ * ⟪e, x - z⟫_ℝ) =
            ‖z‖ ^ (-S.l) * (-translation (deriv S.sourceRad) e (x - z)) := by
          unfold translation; ring
        rwa [hval] at hhd'
    have hPε_lip : ∀ᵐ z ∂volume,
        LipschitzOnWith (Real.nnabs (bndP z)) (fun s => ‖z‖ ^ (-S.l) * Wε (x + s • e - z))
          (ball (0 : ℝ) δ) := by
      filter_upwards [(volume : Measure (Space n)).ae_ne x] with z hzx
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
      have hnn : 0 ≤ bndP z := by
        have hxz : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzx)
        dsimp only [bndP]
        refine add_nonneg ?_ ?_
        · by_cases hz : z ∈ ball (0 : Space n) R₀
          · rw [indicator_of_mem hz]; unfold L_near; have := S.sourceRad_pos hε; positivity
          · rw [indicator_of_notMem hz]
        · rw [S.sourceRad_eq_source hxz]
          have := S.sourceRad_pos (norm_pos_iff.mpr hxz)
          unfold L_far; positivity
      rw [Real.coe_nnabs, abs_of_nonneg hnn, dist_eq_norm, dist_eq_norm]
      exact hWε_lip_bound z hzx s₁ hs₁ s₂ hs₂
    have hPε_hasDeriv := hasDerivAt_integral_of_dominated_loc_of_lip
      (Metric.ball_mem_nhds 0 hδ) hPε_meas hPε_int0
      (by
        have hm1 : Measurable (fun z : Space n => ‖z‖ ^ (-S.l)) := by fun_prop
        have hm2 : Measurable (deriv S.sourceRad) := measurable_deriv S.sourceRad
        have hm3 : Measurable (fun y : Space n => -translation (deriv S.sourceRad) e y) := by
          unfold translation
          exact ((hm2.comp measurable_norm).neg.div measurable_norm |>.mul
            (continuous_const.inner continuous_id).measurable).neg
        have hm4 : MeasurableSet {y : Space n | ε < ‖y‖} :=
          (isOpen_lt continuous_const continuous_norm).measurableSet
        exact (hm1.mul ((hm3.indicator hm4).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
      hPε_lip hbndP_int hPε_deriv_pt
    -- Change variable `y = x - z` in `Pε_deriv_fn` and fold onto `half e`
    have hPε_int_y : Integrable (fun y => riesz S.l x y *
        ({y : Space n | ε < ‖y‖}.indicator (fun y => translation (deriv S.sourceRad) e y) y)) volume := by
      have h1 := (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).integrable_comp_of_integrable
        hPε_hasDeriv.1.neg
      refine h1.congr (.of_forall fun y => ?_)
      dsimp only [Function.comp_def, Pi.neg_apply, Pε_deriv_fn, riesz]
      rw [sub_sub_cancel, ← mul_neg]
      by_cases hy : ε < ‖y‖ <;> simp [hy]
    have hPε_fold : -deriv Pε 0 =
        ∫ y in half e ∩ {y : Space n | ε < ‖y‖},
          difference S.l e x y * translation (deriv S.sourceRad) e y ∂volume := by
      rw [hPε_hasDeriv.2.deriv, ← integral_neg]
      have htr := (Measure.measurePreserving_sub_left (volume : Measure (Space n)) x).integral_comp
        (Homeomorph.subLeft x).measurableEmbedding (fun z => -Pε_deriv_fn z)
      rw [← htr]
      have hrew : (∫ y, -Pε_deriv_fn (x - y)) =
          ∫ y, riesz S.l x y * ({y : Space n | ε < ‖y‖}.indicator
            (fun y => translation (deriv S.sourceRad) e y) y) := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only [Pε_deriv_fn, riesz]
        rw [sub_sub_cancel, ← mul_neg]
        by_cases hy : ε < ‖y‖ <;> simp [hy]
      rw [hrew]
      have hodd_ind : ∀ᵐ y ∂volume,
          ({y : Space n | ε < ‖y‖}.indicator (fun y => translation (deriv S.sourceRad) e y) (σ e y)) =
            -({y : Space n | ε < ‖y‖}.indicator (fun y => translation (deriv S.sourceRad) e y) y) :=
        .of_forall fun y => by
          by_cases hy : ε < ‖y‖
          · have h1 : σ e y ∈ {y : Space n | ε < ‖y‖} := by simpa [(σ e).norm_map] using hy
            have h2 : y ∈ {y : Space n | ε < ‖y‖} := hy
            rw [indicator_of_mem h1, indicator_of_mem h2, OddReflection.translation_odd]
          · have h1 : σ e y ∉ {y : Space n | ε < ‖y‖} := by simpa [(σ e).norm_map] using hy
            have h2 : y ∉ {y : Space n | ε < ‖y‖} := hy
            rw [indicator_of_notMem h1, indicator_of_notMem h2, neg_zero]
      have hfold := integral_odd_fold (σ e).measurePreserving (volume_hyperplane_zero he)
        hPε_int_y hodd_ind
      rw [hfold]
      have hmeas_gt : MeasurableSet {y : Space n | ε < ‖y‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      rw [← setIntegral_indicator hmeas_gt]
      refine setIntegral_congr_fun (half_measurable e) fun y _ => ?_
      by_cases hy : ε < ‖y‖ <;> simp [difference, hy]
    -- Part 3: Combine `X_pot (x + s • e) = Pε s + Rε s` for `s ∈ ball 0 δ`!
    have hsplit_X : ∀ᶠ s in 𝓝 (0 : ℝ),
        MovingPlanes.X S.l E.γ E.Q S.V (x + s • e) = Pε s + Rε s := by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
      have hxs0 : x + s • e ≠ 0 := by
        have hs' : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hse : ‖s • e‖ < ‖x‖ / 8 := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |s| * ‖e‖ < δ * ‖e‖ := mul_lt_mul_of_pos_right hs' hen
            _ = ‖x‖ / 8 := by unfold δ; field_simp [hen.ne']
        have := norm_sub_norm_le x (-(s • e))
        rw [sub_neg_eq_add, norm_neg] at this
        exact norm_pos_iff.mp (by linarith)
      have hXs_int : Integrable (fun y => riesz S.l (x + s • e) y *
          MovingPlanes.source E.γ E.Q S.V y) volume := by
        by_contra hni
        have h1 : S.U (x + s • e) = ‖x + s • e‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V (x + s • e) :=
          S.rowU (x + s • e) hxs0
        have hux := S.regU.pos (x + s • e) hxs0
        have h0 : MovingPlanes.X S.l E.γ E.Q S.V (x + s • e) = 0 := integral_undef hni
        rw [h0, mul_zero] at h1
        exact hux.ne' h1
      have hPε_s_eq : Pε s = ∫ y, riesz S.l (x + s • e) y * Wε y := by
        have htr := (Measure.measurePreserving_sub_left (volume : Measure (Space n)) (x + s • e)).integral_comp
          (Homeomorph.subLeft (x + s • e)).measurableEmbedding (fun z => ‖z‖ ^ (-S.l) * Wε (x + s • e - z))
        dsimp only [Pε]
        rw [← htr]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp [riesz, sub_sub_cancel]
      have hPε_s_int : Integrable (fun y => riesz S.l (x + s • e) y * Wε y) volume := by
        have hm : AEStronglyMeasurable (fun y => riesz S.l (x + s • e) y * Wε y) volume :=
          ((by unfold riesz; fun_prop : Measurable (fun y : Space n => riesz S.l (x + s • e) y)).mul
            hWε_cont.measurable).aestronglyMeasurable
        refine hXs_int.mono' hm ?_
        filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy0
        unfold riesz
        rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hWε_pos y).le)]
        exact mul_le_mul_of_nonneg_left (hWε_le y hy0) (rpow_nonneg (norm_nonneg _) _)
      have hsub_eq : (∫ y, riesz S.l (x + s • e) y * (MovingPlanes.source E.γ E.Q S.V y - Wε y)) = Rε s := by
        dsimp only [Rε]
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (.of_forall fun y => ?_)
        by_cases hy : y ∈ ball (0 : Space n) ε
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          have hge : ε ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy
          dsimp only; rw [hWε_eq y hge, sub_self, mul_zero]
      rw [hPε_s_eq, ← hsub_eq, ← integral_add hPε_s_int (hXs_int.sub hPε_s_int |>.congr
        (.of_forall fun y => by dsimp only [Pi.sub_apply]; ring))]
      unfold MovingPlanes.X
      refine integral_congr_ae (.of_forall fun y => by ring)
    have hX_deriv : HasDerivAt (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e))
        (deriv Pε 0 + deriv Rε 0) (0 : ℝ) := by
      have hsum := hPε_hasDeriv.2.add hRε_deriv
      rw [← hPε_hasDeriv.2.deriv, ← hRε_deriv.deriv] at hsum
      exact hsum.congr_of_eventuallyEq hsplit_X
    have hdiff_int : IntegrableOn (fun y => difference S.l e x y * translation (deriv S.sourceRad) e y)
        (half e ∩ {y : Space n | ε < ‖y‖}) volume := by
      have hmeas_gt : MeasurableSet {y : Space n | ε < ‖y‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have h1 := hPε_int_y.integrableOn (s := half e ∩ {y : Space n | ε < ‖y‖})
      have hhm : AEStronglyMeasurable (fun y => difference S.l e x y * translation (deriv S.sourceRad) e y)
          (volume.restrict (half e ∩ {y : Space n | ε < ‖y‖})) := by
        have hm1 : Measurable (fun y : Space n => difference S.l e x y) := by
          unfold difference riesz; fun_prop
        have hm2 : Measurable (fun y : Space n => translation (deriv S.sourceRad) e y) := by
          unfold translation
          exact (((measurable_deriv S.sourceRad).comp measurable_norm).neg.div measurable_norm).mul
            (continuous_const.inner continuous_id).measurable
        exact (hm1.mul hm2).aestronglyMeasurable.restrict
      refine h1.mono' hhm ?_
      filter_upwards [ae_restrict_mem ((half_measurable e).inter hmeas_gt),
        ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne x)] with y hy hyx
      have hy_half : y ∈ half e := hy.1
      have hy_gt : ε < ‖y‖ := hy.2
      have hdiff_pos : 0 < difference S.l e x y := kernel_pos hl hx hy_half (Ne.symm hyx)
      have hdiff_le : difference S.l e x y ≤ riesz S.l x y :=
        sub_le_self _ (rpow_nonneg (norm_nonneg _) _)
      have htr_nn : 0 ≤ translation (deriv S.sourceRad) e y := by
        have hderiv_nonpos : deriv S.sourceRad ‖y‖ ≤ 0 := by
          rw [← derivWithin_of_isOpen isOpen_Ioi (show ‖y‖ ∈ Ioi (0 : ℝ) from hε.trans hy_gt)]
          exact S.sourceRad_strictAnti.antitoneOn.derivWithin_nonpos
        unfold translation
        exact mul_nonneg (div_nonneg (neg_nonneg.mpr hderiv_nonpos) (norm_nonneg _)) hy_half.le
      rw [Real.norm_of_nonneg (mul_nonneg hdiff_pos.le htr_nn),
        indicator_of_mem (show y ∈ {y : Space n | ε < ‖y‖} from hy_gt)]
      exact mul_le_mul_of_nonneg_right hdiff_le htr_nn
    refine ⟨hdiff_int, ?_⟩
    rw [hX_deriv.deriv, neg_add, ← hPε_fold]
    simpa [sub_eq_add_neg] using hRε_bound
  -- Pass `ε_k = ‖x‖ / (4 * (k + 2)) → 0` via Dominated Convergence + Monotone Convergence (`lintegral_iSup`)!
  let seq : ℕ → ℝ := fun k => ‖x‖ / (4 * ((k : ℝ) + 2))
  have hseq_pos : ∀ k, 0 < seq k := fun k => by unfold seq; positivity
  have hseq_lt : ∀ k, seq k < ‖x‖ / 4 := fun k => by
    unfold seq
    have h1 : (4 : ℝ) < 4 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_div_of_pos_left hxn (by positivity) h1
  have hseq_anti : Antitone seq := fun k₁ k₂ hk => by
    unfold seq
    have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
    exact div_le_div_of_nonneg_left hxn.le (by positivity) (by linarith)
  have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 := h1.const_mul (‖x‖ / 4)
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    unfold seq
    field_simp
  let g : Space n → ℝ := fun y => difference S.l e x y * translation (deriv S.sourceRad) e y
  have hg_meas : Measurable g := by
    have hm1 : Measurable (fun y : Space n => difference S.l e x y) := by
      unfold difference riesz; fun_prop
    have hm2 : Measurable (fun y : Space n => translation (deriv S.sourceRad) e y) := by
      unfold translation
      exact (((measurable_deriv S.sourceRad).comp measurable_norm).neg.div measurable_norm).mul
        (continuous_const.inner continuous_id).measurable
    exact hm1.mul hm2
  have hg_nn : ∀ᵐ y ∂volume.restrict (half e), 0 ≤ g y := by
    filter_upwards [ae_restrict_mem (half_measurable e),
      ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne x)] with y hy hyx
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr (by intro h0; simp [half, h0] at hy)
    have hderiv_nonpos : deriv S.sourceRad ‖y‖ ≤ 0 := by
      rw [← derivWithin_of_isOpen isOpen_Ioi (show ‖y‖ ∈ Ioi (0 : ℝ) from hy0)]
      exact S.sourceRad_strictAnti.antitoneOn.derivWithin_nonpos
    have htr_nn : 0 ≤ translation (deriv S.sourceRad) e y := by
      unfold translation
      exact mul_nonneg (div_nonneg (neg_nonneg.mpr hderiv_nonpos) (norm_nonneg _)) hy.le
    exact mul_nonneg (kernel_pos hl hx hy (Ne.symm hyx)).le htr_nn
  let I : ℕ → ℝ := fun k => ∫ y in half e ∩ {y : Space n | seq k < ‖y‖}, g y ∂volume
  let L₀ : ℝ := -deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) (0 : ℝ)
  have hball_zero : Tendsto (fun k => ∫ y in ball (0 : Space n) (seq k),
      MovingPlanes.source E.γ E.Q S.V y) atTop (𝓝 (0 : ℝ)) := by
    have hrew : ∀ k, (∫ y in ball (0 : Space n) (seq k), MovingPlanes.source E.γ E.Q S.V y) =
        ∫ y, (ball (0 : Space n) (seq k)).indicator (MovingPlanes.source E.γ E.Q S.V) y :=
      fun k => (integral_indicator measurableSet_ball).symm
    simp_rw [hrew]
    have hdom_int : Integrable ((ball (0 : Space n) (‖x‖ / 2)).indicator
        (MovingPlanes.source E.γ E.Q S.V)) volume :=
      hsrc_ball.integrable_indicator measurableSet_ball
    have hlim := tendsto_integral_of_dominated_convergence
      (bound := (ball (0 : Space n) (‖x‖ / 2)).indicator (MovingPlanes.source E.γ E.Q S.V))
      (F := fun k y => (ball (0 : Space n) (seq k)).indicator (MovingPlanes.source E.γ E.Q S.V) y)
      (f := fun _ => (0 : ℝ))
      (fun k => ((hsrc_ball.mono_set (Metric.ball_subset_ball (by linarith [hseq_lt k]))).integrable_indicator
        measurableSet_ball).1)
      hdom_int
      (fun k => by
        filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy0
        have hsrc_nn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y := by
          rw [S.sourceRad_eq_source hy0]; exact (S.sourceRad_pos (norm_pos_iff.mpr hy0)).le
        by_cases hy : y ∈ ball (0 : Space n) (seq k)
        · have hy2 : y ∈ ball (0 : Space n) (‖x‖ / 2) :=
            Metric.ball_subset_ball (by linarith [hseq_lt k]) hy
          rw [indicator_of_mem hy, indicator_of_mem hy2, Real.norm_of_nonneg hsrc_nn]
        · rw [indicator_of_notMem hy, norm_zero]
          by_cases hy2 : y ∈ ball (0 : Space n) (‖x‖ / 2)
          · rw [indicator_of_mem hy2]; exact hsrc_nn
          · rw [indicator_of_notMem hy2])
      (by
        filter_upwards [(volume : Measure (Space n)).ae_ne 0] with y hy0
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hseq_tendsto.eventually (gt_mem_nhds hyn)] with k hk
        have hnot : y ∉ ball (0 : Space n) (seq k) := by
          simpa [mem_ball_zero_iff, not_lt] using hk.le
        rw [indicator_of_notMem hnot])
    simpa only [integral_zero] using hlim
  have hI_tendsto : Tendsto I atTop (𝓝 L₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hC_lim : Tendsto (fun k => (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) *
        ∫ y in ball (0 : Space n) (seq k), MovingPlanes.source E.γ E.Q S.V y) atTop (𝓝 0) := by
      simpa only [mul_zero] using hball_zero.const_mul (S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1))
    filter_upwards [hC_lim.eventually (gt_mem_nhds hδ)] with k hk
    rw [Real.dist_eq, abs_sub_comm]
    dsimp only [L₀, I, g]
    exact ((hstep (seq k) (hseq_pos k) (hseq_lt k)).2).trans_lt hk
  have hI_nn : ∀ k, 0 ≤ I k := fun k =>
    integral_nonneg_of_ae (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hg_nn)
  have hL₀_nn : 0 ≤ L₀ := ge_of_tendsto hI_tendsto (Eventually.of_forall hI_nn)
  have hI_mono : Monotone I := fun k₁ k₂ hk => by
    have hsub : half e ∩ {y : Space n | seq k₁ < ‖y‖} ⊆ half e ∩ {y : Space n | seq k₂ < ‖y‖} :=
      inter_subset_inter_right _ fun y hy => (hseq_anti hk).trans_lt hy
    have hnn₂ : ∀ᵐ y ∂volume.restrict (half e ∩ {y : Space n | seq k₂ < ‖y‖}), 0 ≤ g y :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hg_nn
    exact setIntegral_mono_set (hstep (seq k₂) (hseq_pos k₂) (hseq_lt k₂)).1 hnn₂
      (Eventually.of_forall hsub)
  -- Apply `lintegral_iSup` to `F k y = 1_{seq k < ‖y‖}(y) * ENNReal.ofReal (g y)` on `volume.restrict (half e)`
  let F : ℕ → Space n → ℝ≥0∞ := fun k =>
    ({y : Space n | seq k < ‖y‖}).indicator (fun y => ENNReal.ofReal (g y))
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    (ENNReal.measurable_ofReal.comp hg_meas).indicator
      (isOpen_lt continuous_const continuous_norm).measurableSet
  have hF_mono : Monotone F := fun k₁ k₂ hk y => by
    dsimp only [F]
    by_cases h1 : y ∈ {y : Space n | seq k₁ < ‖y‖}
    · have h2 : y ∈ {y : Space n | seq k₂ < ‖y‖} := (hseq_anti hk).trans_lt h1
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · rw [indicator_of_notMem h1]; exact bot_le
  have hF_iSup : ∀ᵐ y ∂volume.restrict (half e), (⨆ k, F k y) = ENNReal.ofReal (g y) := by
    filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr (by intro h0; simp [half, h0] at hy)
    refine le_antisymm (iSup_le fun k => by
      dsimp only [F]
      by_cases h : y ∈ {y : Space n | seq k < ‖y‖}
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]; exact bot_le) ?_
    obtain ⟨k, hk⟩ := (hseq_tendsto.eventually (gt_mem_nhds hy0)).exists
    refine le_iSup_of_le k ?_
    dsimp only [F]
    have hk' : y ∈ {y : Space n | seq k < ‖y‖} := hk
    rw [indicator_of_mem hk']
  have hF_lint : ∀ k, (∫⁻ y in half e, F k y ∂volume) = ENNReal.ofReal (I k) := fun k => by
    have hmeas_gt : MeasurableSet {y : Space n | seq k < ‖y‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [lintegral_indicator hmeas_gt, Measure.restrict_restrict hmeas_gt, inter_comm]
    have hnn_k : ∀ᵐ y ∂volume.restrict (half e ∩ {y : Space n | seq k < ‖y‖}), 0 ≤ g y :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hg_nn
    exact (ofReal_integral_eq_lintegral_ofReal (hstep (seq k) (hseq_pos k) (hseq_lt k)).1 hnn_k).symm
  have hlint_eq : (∫⁻ y in half e, ENNReal.ofReal (g y) ∂volume) = ENNReal.ofReal L₀ := by
    rw [← lintegral_congr_ae hF_iSup, lintegral_iSup hF_meas hF_mono]
    simp_rw [hF_lint]
    have ht1 : Tendsto (fun k => ENNReal.ofReal (I k)) atTop (𝓝 (ENNReal.ofReal L₀)) :=
      (ENNReal.continuous_ofReal.tendsto L₀).comp hI_tendsto
    have ht2 : Tendsto (fun k => ENNReal.ofReal (I k)) atTop (𝓝 (⨆ k, ENNReal.ofReal (I k))) :=
      tendsto_atTop_iSup fun k₁ k₂ hk => ENNReal.ofReal_le_ofReal (hI_mono hk)
    exact tendsto_nhds_unique ht2 ht1
  have hg_int : IntegrableOn g (half e) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ y in half e, ‖g y‖ₑ ∂volume) = ∫⁻ y in half e, ENNReal.ofReal (g y) ∂volume :=
      lintegral_congr_ae (hg_nn.mono fun y hy => Real.enorm_eq_ofReal hy)
    rw [hcongr, hlint_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hg_int, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hg_int hg_nn
  rw [hlint_eq] at hof
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn) hL₀_nn).mp hof).symm

/-- Radial profile `uRad r = U (r • pole)`. -/
def uRad (r : ℝ) : ℝ := S.U (r • S.pole)

lemma uRad_eq {x : Space n} (_hx : x ≠ 0) : S.U x = S.uRad ‖x‖ := by
  unfold uRad
  have hnorm : ‖x‖ = ‖‖x‖ • S.pole‖ := by simp [norm_smul, S.pole_norm]
  exact S.physU.2.1.1 hnorm

lemma uRad_contDiffOn : ContDiffOn ℝ 1 S.uRad (Ioi 0) := by
  have hline : ContDiffOn ℝ 1 (fun r : ℝ => r • S.pole) (Ioi 0) :=
    (contDiff_id.smul contDiff_const).contDiffOn
  refine S.physU.2.2.2.1.comp hline fun r hr => ?_
  intro h0
  have := congrArg norm h0
  rw [norm_smul, Real.norm_of_nonneg (show 0 < r from hr).le, S.pole_norm, mul_one, norm_zero] at this
  exact (show 0 < r from hr).ne' this

/-- For every `x ≠ 0`, `score S.U e x` equals the radial translation derivative divided by `U x`. -/
lemma score_eq_radial {e x : Space n} (hx : x ≠ 0) :
    score S.U e x = translation (deriv S.uRad) e x / S.U x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hhd_rad : HasDerivAt S.uRad (deriv S.uRad ‖x‖) ‖x‖ :=
    ((S.uRad_contDiffOn.differentiableOn one_ne_zero _ hxn).differentiableAt
      (isOpen_Ioi.mem_nhds hxn)).hasDerivAt
  have hhd_line := OddReflection.radial_deriv hx hhd_rad e
  have hev : (fun t : ℝ => S.U (x + t • e)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => S.uRad ‖x + t • e‖ := by
    have hopen : IsOpen {t : ℝ | x + t • e ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds (by simpa using hx)] with t ht
    exact S.uRad_eq ht
  have hhd_U : HasDerivAt (fun t : ℝ => S.U (x + t • e)) (deriv S.uRad ‖x‖ / ‖x‖ * ⟪e, x⟫_ℝ) 0 :=
    hhd_line.congr_of_eventuallyEq hev
  unfold score translation
  rw [hhd_U.deriv]
  ring

lemma score_odd {e x : Space n} (hx : x ≠ 0) :
    score S.U e (σ e x) = -score S.U e x := by
  have hx' : σ e x ≠ 0 := by intro h0; exact hx ((σ e).map_eq_zero_iff.mp h0)
  rw [S.score_eq_radial hx', S.score_eq_radial hx, OddReflection.translation_odd,
    S.physU.2.1.1 ((σ e).norm_map x), neg_div]

lemma score_continuousOn (e : Space n) : ContinuousOn (score S.U e) ({(0 : Space n)}ᶜ) := by
  have hcont_rad : ContinuousOn (fun x : Space n => translation (deriv S.uRad) e x / S.U x) ({(0 : Space n)}ᶜ) := by
    have hd_cont : ContinuousOn (deriv S.uRad) (Ioi 0) :=
      S.uRad_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have h1 : ContinuousOn (fun x : Space n => -deriv S.uRad ‖x‖ / ‖x‖ * ⟪e, x⟫_ℝ) ({(0 : Space n)}ᶜ) := by
      refine (((hd_cont.comp continuous_norm.continuousOn fun x hx =>
        norm_pos_iff.mpr (by simpa using hx)).neg).div continuous_norm.continuousOn
        fun x hx => (norm_pos_iff.mpr (by simpa using hx)).ne').mul
        (continuous_const.inner continuous_id).continuousOn
    exact h1.div (fun x hx => (S.regU.cont x (by simpa using hx)).continuousWithinAt)
      fun x hx => (S.regU.pos x (by simpa using hx)).ne'
  exact hcont_rad.congr fun x hx => S.score_eq_radial (by simpa using hx)

/-- Auxiliary radial drift `bVec e x = ⟪e, x⟫ / ‖x‖²` appearing in the weighted score identity. -/
def bVec (e x : Space n) : ℝ := ⟪e, x⟫_ℝ / ‖x‖ ^ 2

lemma bVec_pos {e x : Space n} (hx : x ∈ half e) : 0 < bVec e x := by
  have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
  exact div_pos hx (sq_pos_of_pos (norm_pos_iff.mpr hx0))

lemma bVec_measurable (e : Space n) : Measurable (bVec e) :=
  (continuous_const.inner continuous_id).measurable.div (measurable_norm.pow_const 2)

/-- The reflected difference kernel is symmetric in `(x, y)`. -/
lemma difference_symm (l : ℝ) (e x y : Space n) :
    difference l e y x = difference l e x y := by
  unfold difference riesz
  have h1 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have h2 : ‖y - σ e x‖ = ‖x - σ e y‖ := by
    calc ‖y - σ e x‖ = ‖σ e (y - σ e x)‖ := ((σ e).norm_map _).symm
      _ = ‖σ e y - x‖ := by rw [map_sub, OddReflection.reflect_twice]
      _ = ‖x - σ e y‖ := norm_sub_rev _ _
  rw [h1, h2]

/-- The odd conditional kernel equals `fullKernel x y - fullKernel x (σ e y)` off `{0}`. -/
lemma conditional_eq_sub_fullKernel {e x y : Space n} (hx : x ≠ 0) (hy : y ≠ 0) :
    conditional S.l E.β E.γ S.mass S.U S.V e x y =
      S.fullKernel x y - S.fullKernel x (σ e y) := by
  have hVσ : S.V (σ e y) = S.V y := S.physV.2.1.1 ((σ e).norm_map y)
  have hnσ : ‖σ e y‖ = ‖y‖ := (σ e).norm_map y
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hUx : 0 < S.U x := S.regU.pos x hx
  have hVy : 0 < S.V y := S.regV.pos y hy
  unfold conditional fullKernel MovingPlanes.conditionalKernel difference
  rw [hVσ, hnσ, rpow_neg hnx.le, rpow_neg hny.le]
  have hxb : (0 : ℝ) < ‖x‖ ^ E.β := rpow_pos_of_pos hnx _
  have hyg : (0 : ℝ) < ‖y‖ ^ E.γ := rpow_pos_of_pos hny _
  field_simp [hUx.ne', hVy.ne', hxb.ne', hyg.ne']

lemma conditional_flip_eq_swap (e x y : Space n) :
    flip (conditional S.l E.β E.γ S.mass S.U S.V e) y x =
      conditional S.swap.l (swapExp E).β (swapExp E).γ S.swap.mass S.swap.U S.swap.V e y x := by
  unfold flip conditional
  rw [S.swap_mass, difference_symm]
  dsimp only [swap, l, swapExp]
  ring

lemma conditional_measurable (e : Space n) :
    Measurable (Function.uncurry (conditional S.l E.β E.γ S.mass S.U S.V e)) := by
  have hU := S.regU.meas
  have hV := S.regV.meas
  unfold Function.uncurry conditional difference riesz
  have hσ : Measurable (fun p : Space n × Space n => σ e p.2) :=
    (σ e).continuous.measurable.comp measurable_snd
  fun_prop

/-- Exact pointwise translation derivative of the weighted source `W(y) = ‖y‖^{-γ} V(y)^Q`. -/
lemma translation_sourceRad_eq {e y : Space n} (hy : y ≠ 0) :
    translation (deriv S.sourceRad) e y =
      (E.γ * bVec e y + E.Q * score S.V e y) * MovingPlanes.source E.γ E.Q S.V y := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hVy : 0 < S.V y := S.regV.pos y hy
  -- LHS: derivative of `s ↦ source (y + s • e)` via `sourceRad`
  have hhd_rad : HasDerivAt S.sourceRad (deriv S.sourceRad ‖y‖) ‖y‖ :=
    ((S.sourceRad_contDiffOn.differentiableOn one_ne_zero _ hyn).differentiableAt
      (isOpen_Ioi.mem_nhds hyn)).hasDerivAt
  have hev_src : (fun s : ℝ => MovingPlanes.source E.γ E.Q S.V (y + s • e)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => S.sourceRad ‖y + s • e‖ := by
    have hopen : IsOpen {s : ℝ | y + s • e ≠ 0} := isOpen_ne.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds (by simpa using hy)] with s hs
    exact S.sourceRad_eq_source hs
  have hhd1 : HasDerivAt (fun s : ℝ => MovingPlanes.source E.γ E.Q S.V (y + s • e))
      (deriv S.sourceRad ‖y‖ / ‖y‖ * ⟪e, y⟫_ℝ) 0 :=
    (OddReflection.radial_deriv hy hhd_rad e).congr_of_eventuallyEq hev_src
  -- RHS: derivative of `s ↦ ‖y + s • e‖^{-γ} * V(y + s • e)^Q` via product + chain rule
  have hhd_pow : HasDerivAt (fun s : ℝ => ‖y + s • e‖ ^ (-E.γ))
      ((-E.γ * ‖y‖ ^ (-E.γ - 1)) / ‖y‖ * ⟪e, y⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r ^ (-E.γ)) ((-E.γ) * ‖y‖ ^ (-E.γ - 1)) ‖y‖ :=
      Real.hasDerivAt_rpow_const (Or.inl hyn.ne')
    exact OddReflection.radial_deriv hy h1 e
  have hhd_V : HasDerivAt (fun s : ℝ => S.V (y + s • e))
      (deriv (fun s : ℝ => S.V (y + s • e)) 0) (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ => y + s • e) e (0 : ℝ) := by
      have h := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id' (0 : ℝ)).smul_const e)
      rw [zero_add, one_smul] at h
      exact h
    have h2 : DifferentiableAt ℝ S.V (y + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (S.physV.2.2.2.1.differentiableOn one_ne_zero y hy).differentiableAt
        (isOpen_ne.mem_nhds hy)
    exact (h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).differentiableAt.hasDerivAt
  have hhd_VQ : HasDerivAt (fun s : ℝ => S.V (y + s • e) ^ E.Q)
      (E.Q * S.V y ^ (E.Q - 1) * deriv (fun s : ℝ => S.V (y + s • e)) 0) (0 : ℝ) := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ E.Q) (E.Q * S.V y ^ (E.Q - 1)) (S.V (y + (0 : ℝ) • e)) := by
      rw [zero_smul, add_zero]
      exact Real.hasDerivAt_rpow_const (Or.inl hVy.ne')
    exact h1.comp (0 : ℝ) hhd_V
  have hhd2 : HasDerivAt (fun s : ℝ => MovingPlanes.source E.γ E.Q S.V (y + s • e))
      (((-E.γ * ‖y‖ ^ (-E.γ - 1)) / ‖y‖ * ⟪e, y⟫_ℝ) * S.V y ^ E.Q +
        ‖y‖ ^ (-E.γ) * (E.Q * S.V y ^ (E.Q - 1) * deriv (fun s : ℝ => S.V (y + s • e)) 0)) (0 : ℝ) := by
    have hmul := hhd_pow.mul hhd_VQ
    rw [zero_smul, add_zero] at hmul
    exact hmul
  have heq := hhd1.unique hhd2
  have hpow_y : ‖y‖ ^ (-E.γ - 1) = ‖y‖ ^ (-E.γ) / ‖y‖ := by
    rw [rpow_sub hyn, rpow_one]
  have hpow_V : S.V y ^ (E.Q - 1) = S.V y ^ E.Q / S.V y := by
    rw [rpow_sub hVy, rpow_one]
  unfold translation bVec score MovingPlanes.source
  rw [hpow_y, hpow_V] at heq
  have hne : -deriv S.sourceRad ‖y‖ / ‖y‖ * ⟪e, y⟫_ℝ = -(deriv S.sourceRad ‖y‖ / ‖y‖ * ⟪e, y⟫_ℝ) := by ring
  rw [hne, heq]
  field_simp [hyn.ne', hVy.ne']
  ring

/-- **Score positivity and weighted score identity (left):**
For every `x ∈ half e`, `0 < score S.U e x`, `0 < applyK (S.probV.restrict (half e)) K (bVec e) x`,
`K x · * score S.V e ·` and `K x · * bVec e ·` are integrable on `S.probV.restrict (half e)`, and
`score S.U e x = E.β * bVec e x + (E.Q * applyK ... (score S.V e) x + E.γ * applyK ... (bVec e) x)`. -/
lemma score_identity_left {e x : Space n} (hx : x ∈ half e) :
    0 < score S.U e x ∧
    0 < bVec e x ∧
    0 < applyK (S.probV.restrict (half e)) (conditional S.l E.β E.γ S.mass S.U S.V e) (bVec e) x ∧
    Integrable (fun y => conditional S.l E.β E.γ S.mass S.U S.V e x y * score S.V e y)
      (S.probV.restrict (half e)) ∧
    Integrable (fun y => conditional S.l E.β E.γ S.mass S.U S.V e x y * bVec e y)
      (S.probV.restrict (half e)) ∧
    score S.U e x = E.β * bVec e x +
      (E.Q * applyK (S.probV.restrict (half e)) (conditional S.l E.β E.γ S.mass S.U S.V e) (score S.V e) x +
       E.γ * applyK (S.probV.restrict (half e)) (conditional S.l E.β E.γ S.mass S.U S.V e) (bVec e) x) := by
  have := S.neZero
  have := S.probV_nullSingleton
  have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have he : e ≠ 0 := by intro h0; simp [half, h0] at hx
  have hl : 0 < S.l := S.l_pos
  have hUx : 0 < S.U x := S.regU.pos x hx0
  have hXpos : 0 < MovingPlanes.X S.l E.γ E.Q S.V x := by
    have h1 := S.rowU x hx0
    have hnorm : 0 < ‖x‖ ^ (-E.β) := rpow_pos_of_pos hxn _
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos hnorm.le hle).not_gt (h1 ▸ hUx)
  obtain ⟨hdiff_int, hdiff_eq⟩ := S.weighted_potential_deriv he hx
  -- Strict positivity of `-deriv (s ↦ X_pot (x + s • e)) 0` via `OddReflection.potential_mode`!
  have hXderiv_pos : 0 < -deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) (0 : ℝ) := by
    exact OddReflection.potential_mode hx hl S.sourceRad_strictAnti
      (fun r hr => ((S.sourceRad_contDiffOn.differentiableOn one_ne_zero r hr).differentiableAt
        (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
      (S.sourceRad_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
      hdiff_int hdiff_eq
  -- Relate `score S.U e x` to `E.β * bVec e x + (-deriv X_pot 0) / X_pot x`
  have hscore_split : score S.U e x = E.β * bVec e x +
      (-deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) (0 : ℝ)) /
        MovingPlanes.X S.l E.γ E.Q S.V x := by
    have hhd_U : HasDerivAt (fun s : ℝ => S.U (x + s • e))
        (deriv (fun s : ℝ => S.U (x + s • e)) 0) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • e) e (0 : ℝ) := by
        have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const e)
        rw [zero_add, one_smul] at h
        exact h
      have h2 : DifferentiableAt ℝ S.U (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (S.physU.2.2.2.1.differentiableOn one_ne_zero x hx0).differentiableAt
          (isOpen_ne.mem_nhds hx0)
      exact (h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).differentiableAt.hasDerivAt
    have hhd_pow : HasDerivAt (fun s : ℝ => ‖x + s • e‖ ^ (-E.β))
        ((-E.β * ‖x‖ ^ (-E.β - 1)) / ‖x‖ * ⟪e, x⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => r ^ (-E.β)) ((-E.β) * ‖x‖ ^ (-E.β - 1)) ‖x‖ :=
        Real.hasDerivAt_rpow_const (Or.inl hxn.ne')
      exact OddReflection.radial_deriv hx0 h1 e
    have hhd_pow_pos : HasDerivAt (fun s : ℝ => ‖x + s • e‖ ^ E.β)
        ((E.β * ‖x‖ ^ (E.β - 1)) / ‖x‖ * ⟪e, x⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => r ^ E.β) (E.β * ‖x‖ ^ (E.β - 1)) ‖x‖ :=
        Real.hasDerivAt_rpow_const (Or.inl hxn.ne')
      exact OddReflection.radial_deriv hx0 h1 e
    have hhd_X : HasDerivAt (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e))
        (deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) 0) 0 := by
      have hev : (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => ‖x + s • e‖ ^ E.β * S.U (x + s • e) := by
        have hopen : IsOpen {s : ℝ | x + s • e ≠ 0} := isOpen_ne.preimage (by fun_prop)
        filter_upwards [hopen.mem_nhds (by simpa using hx0)] with s hs
        symm
        have hrow : S.U (x + s • e) = ‖x + s • e‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V (x + s • e) :=
          S.rowU (x + s • e) hs
        rw [hrow, ← mul_assoc, ← rpow_add (norm_pos_iff.mpr hs), add_neg_cancel, rpow_zero, one_mul]
      exact ((hhd_pow_pos.mul hhd_U).congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    have hevU : (fun s : ℝ => S.U (x + s • e)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => ‖x + s • e‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V (x + s • e) := by
      have hopen : IsOpen {s : ℝ | x + s • e ≠ 0} := isOpen_ne.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds (by simpa using hx0)] with s hs
      exact S.rowU (x + s • e) hs
    have hhd_U2 := (hhd_pow.mul hhd_X).congr_of_eventuallyEq hevU
    have heq := hhd_U.unique hhd_U2
    simp only [zero_smul, add_zero] at heq
    have hpow_x : ‖x‖ ^ (-E.β - 1) = ‖x‖ ^ (-E.β) / ‖x‖ := by
      rw [rpow_sub hxn, rpow_one]
    rw [hpow_x] at heq
    unfold score bVec
    have hrow : S.U x = ‖x‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V x := S.rowU x hx0
    rw [heq, hrow]
    have hxb : (0 : ℝ) < ‖x‖ ^ (-E.β) := rpow_pos_of_pos hxn _
    field_simp [hxn.ne', hxb.ne', hXpos.ne']
    ring
  have hb_pos : 0 < bVec e x := bVec_pos hx
  have hscore_pos : 0 < score S.U e x := by
    rw [hscore_split]
    exact add_pos_of_nonneg_of_pos (mul_nonneg E.admissible.left hb_pos.le) (div_pos hXderiv_pos hXpos)
  -- Helper: symmetric positivity of `score S.V e y` for every `y ∈ half e` (from `S.swap`!)
  -- Wait: avoid circularity by proving `0 < score S.V e y` directly from `S.swap.weighted_potential_deriv`!
  have hscoreV_pos : ∀ y ∈ half e, 0 < score S.V e y := fun y hy => by
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hVy : 0 < S.V y := S.regV.pos y hy0
    have hYpos : 0 < MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V y := by
      have h1 := S.swap.rowU y hy0
      have hnorm : 0 < ‖y‖ ^ (-(swapExp E).β) := rpow_pos_of_pos hyn _
      by_contra hle; push Not at hle
      exact (mul_nonpos_of_nonneg_of_nonpos hnorm.le hle).not_gt (h1 ▸ hVy)
    obtain ⟨hdi, hde⟩ := S.swap.weighted_potential_deriv he hy
    have hYderiv_pos : 0 < -deriv (fun s : ℝ => MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e)) (0 : ℝ) :=
      OddReflection.potential_mode hy S.swap.l_pos S.swap.sourceRad_strictAnti
        (fun r hr => ((S.swap.sourceRad_contDiffOn.differentiableOn one_ne_zero r hr).differentiableAt
          (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (S.swap.sourceRad_contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
        hdi hde
    have hhd_V : HasDerivAt (fun s : ℝ => S.V (y + s • e))
        (deriv (fun s : ℝ => S.V (y + s • e)) 0) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => y + s • e) e (0 : ℝ) := by
        have h := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id' (0 : ℝ)).smul_const e)
        rw [zero_add, one_smul] at h
        exact h
      have h2 : DifferentiableAt ℝ S.V (y + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (S.physV.2.2.2.1.differentiableOn one_ne_zero y hy0).differentiableAt (isOpen_ne.mem_nhds hy0)
      exact (h2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).differentiableAt.hasDerivAt
    have hhd_p1 : HasDerivAt (fun s : ℝ => ‖y + s • e‖ ^ (-E.γ))
        ((-E.γ * ‖y‖ ^ (-E.γ - 1)) / ‖y‖ * ⟪e, y⟫_ℝ) 0 :=
      OddReflection.radial_deriv hy0 (Real.hasDerivAt_rpow_const (Or.inl hyn.ne')) e
    have hhd_p2 : HasDerivAt (fun s : ℝ => ‖y + s • e‖ ^ E.γ)
        ((E.γ * ‖y‖ ^ (E.γ - 1)) / ‖y‖ * ⟪e, y⟫_ℝ) 0 :=
      OddReflection.radial_deriv hy0 (Real.hasDerivAt_rpow_const (Or.inl hyn.ne')) e
    have hhd_Y : HasDerivAt (fun s : ℝ => MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e))
        (deriv (fun s : ℝ => MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e)) 0) 0 := by
      have hev : (fun s : ℝ => MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e)) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => ‖y + s • e‖ ^ E.γ * S.V (y + s • e) := by
        have hopen : IsOpen {s : ℝ | y + s • e ≠ 0} := isOpen_ne.preimage (by fun_prop)
        filter_upwards [hopen.mem_nhds (by simpa using hy0)] with s hs
        have hrow : S.V (y + s • e) = ‖y + s • e‖ ^ (-E.γ) *
            MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e) :=
          S.swap.rowU (y + s • e) hs
        symm
        rw [hrow, ← mul_assoc, ← rpow_add (norm_pos_iff.mpr hs), add_neg_cancel, rpow_zero, one_mul]
      exact ((hhd_p2.mul hhd_V).congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    have hevV : (fun s : ℝ => S.V (y + s • e)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => ‖y + s • e‖ ^ (-E.γ) * MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e) := by
      have hopen : IsOpen {s : ℝ | y + s • e ≠ 0} := isOpen_ne.preimage (by fun_prop)
      filter_upwards [hopen.mem_nhds (by simpa using hy0)] with s hs
      exact S.swap.rowU (y + s • e) hs
    have heq := hhd_V.unique ((hhd_p1.mul hhd_Y).congr_of_eventuallyEq hevV)
    simp only [zero_smul, add_zero] at heq
    have hpow_y : ‖y‖ ^ (-E.γ - 1) = ‖y‖ ^ (-E.γ) / ‖y‖ := by rw [rpow_sub hyn, rpow_one]
    rw [hpow_y] at heq
    have hsplitV : score S.V e y = E.γ * bVec e y +
        (-deriv (fun s : ℝ => MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V (y + s • e)) (0 : ℝ)) /
          MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V y := by
      unfold score bVec
      have hrow : S.V y = ‖y‖ ^ (-E.γ) *
          MovingPlanes.X S.swap.l (swapExp E).γ (swapExp E).Q S.swap.V y := S.swap.rowU y hy0
      rw [heq, hrow]
      have hyg : (0 : ℝ) < ‖y‖ ^ (-E.γ) := rpow_pos_of_pos hyn _
      field_simp [hyn.ne', hyg.ne', hYpos.ne']
      ring
    rw [hsplitV]
    exact add_pos_of_nonneg_of_pos (mul_nonneg E.admissible.right (bVec_pos hy).le) (div_pos hYderiv_pos hYpos)
  -- Convert the `volume`-integral on `half e` into a `S.probV.restrict (half e)` integral via `conditional`!
  let K := conditional S.l E.β E.γ S.mass S.U S.V e
  have hd_meas : Measurable (fun y : Space n => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) :=
    measurable_const.mul (S.regV.meas.enorm.pow_const _)
  have hd_lt : ∀ᵐ y ∂volume.restrict (half e),
      (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1) < ∞ :=
    .of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
      (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.Q_pos]) enorm_ne_top)
  have hprobV_restrict : S.probV.restrict (half e) =
      (volume.restrict (half e)).withDensity (fun y => (ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)) := by
    rw [S.probV_eq_withDensity, restrict_withDensity (half_measurable e)]
  -- Pointwise identity on `half e`: density * K x y = difference S.l e x y * source y / X_pot x!
  have hdens_K : ∀ y ∈ half e,
      ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)).toReal * K x y =
        difference S.l e x y * MovingPlanes.source E.γ E.Q S.V y /
          MovingPlanes.X S.l E.γ E.Q S.V x := fun y hy => by
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hVy : 0 < S.V y := S.regV.pos y hy0
    have hden : ((ENNReal.ofReal S.mass)⁻¹ * ‖S.V y‖ₑ ^ (E.Q + 1)).toReal =
        S.mass⁻¹ * S.V y ^ (E.Q + 1) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S.mass_pos.le,
        ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVy.le, ENNReal.toReal_ofReal hVy.le]
    rw [hden]
    dsimp only [K]
    unfold conditional MovingPlanes.source
    have hrow : S.U x = ‖x‖ ^ (-E.β) * MovingPlanes.X S.l E.γ E.Q S.V x := S.rowU x hx0
    rw [hrow, rpow_add_one hVy.ne', rpow_neg hxn.le, rpow_neg hyn.le]
    have hxb : (0 : ℝ) < ‖x‖ ^ E.β := rpow_pos_of_pos hxn _
    have hyg : (0 : ℝ) < ‖y‖ ^ E.γ := rpow_pos_of_pos hyn _
    field_simp [S.mass_pos.ne', hXpos.ne', hVy.ne', hxb.ne', hyg.ne']
  -- Integrability of the weighted sum `y ↦ K x y * (E.γ * bVec e y + E.Q * score S.V e y)` on `S.probV.restrict (half e)`
  have hsum_int : Integrable (fun y => K x y * (E.γ * bVec e y + E.Q * score S.V e y))
      (S.probV.restrict (half e)) := by
    rw [hprobV_restrict]
    refine (integrable_withDensity_iff_integrable_smul₀' hd_meas.aemeasurable hd_lt).mpr ?_
    refine (hdiff_int.div_const (MovingPlanes.X S.l E.γ E.Q S.V x)).congr ?_
    filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    rw [smul_eq_mul, ← mul_assoc, hdens_K y hy, S.translation_sourceRad_eq hy0]
    ring
  have hsum_eq : (∫ y in half e, K x y * (E.γ * bVec e y + E.Q * score S.V e y) ∂S.probV) =
      (-deriv (fun s : ℝ => MovingPlanes.X S.l E.γ E.Q S.V (x + s • e)) (0 : ℝ)) /
        MovingPlanes.X S.l E.γ E.Q S.V x := by
    rw [hprobV_restrict, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt,
      hdiff_eq, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    rw [smul_eq_mul, ← mul_assoc, hdens_K y hy, S.translation_sourceRad_eq hy0]
    ring
  -- Separate `K x y * score S.V e y` (dominated by `E.Q⁻¹` times the sum!)
  have hK_meas : Measurable (K x) := (S.conditional_measurable e).comp (measurable_const.prodMk measurable_id)
  have hscoreV_aem : AEStronglyMeasurable (score S.V e) (S.probV.restrict (half e)) := by
    have hc : ContinuousOn (score S.V e) (half e) :=
      (S.swap.score_continuousOn e).mono fun y hy => by rintro rfl; simp [half] at hy
    exact hc.aestronglyMeasurable (half_measurable e)
  have hKY_int : Integrable (fun y => K x y * score S.V e y) (S.probV.restrict (half e)) := by
    refine (hsum_int.div_const E.Q).mono' (hK_meas.aestronglyMeasurable.mul hscoreV_aem) ?_
    filter_upwards [ae_restrict_mem (half_measurable e),
      (S.probV.restrict (half e)).ae_ne x] with y hy hyx
    have hKp : 0 < K x y := conditional_pos hx hy (Ne.symm hyx) hl S.mass_pos hUx
      (S.regV.pos y (by intro h0; simp [half, h0] at hy))
    have hYp : 0 < score S.V e y := hscoreV_pos y hy
    have hbp : 0 < bVec e y := bVec_pos hy
    rw [Real.norm_of_nonneg (mul_nonneg hKp.le hYp.le), le_div_iff₀ S.ids.Q_pos]
    have h1 : E.Q * score S.V e y ≤ E.γ * bVec e y + E.Q * score S.V e y :=
      le_add_of_nonneg_left (mul_nonneg E.admissible.right hbp.le)
    calc K x y * score S.V e y * E.Q = K x y * (E.Q * score S.V e y) := by ring
      _ ≤ K x y * (E.γ * bVec e y + E.Q * score S.V e y) :=
          mul_le_mul_of_nonneg_left h1 hKp.le
  -- Also prove `K x y * bVec e y` is integrable on `S.probV.restrict (half e)`!
  -- Notice: if `E.γ > 0`, it's dominated by `E.γ⁻¹` times `hsum_int`; for ALL `E.γ ≥ 0` (including `γ = 0`),
  -- wait: `bVec e y = ⟪e, y⟫ / ‖y‖² ≤ ‖e‖ / ‖y‖`! Is `K x y * ‖y‖⁻¹` integrable when `γ = 0`?
  -- CHECK! On `ball 0 (‖x‖/2)`, `K x y * (density) ~ difference x y * source y ~ ‖x‖^{-l-1} ‖y‖ * ‖y‖^{-γ} V(y)^Q`,
  -- so `‖y‖ * ‖y‖⁻¹ = 1` cancels the `1/‖y‖` pole!!
  -- Even better: for EVERY `y ∈ half e` with `‖y‖ < ‖x‖/2`, by MVT on `y ↦ riesz l x y`:
  -- `difference S.l e x y = riesz S.l x y - riesz S.l x (σ e y) ≤ C_x * ‖y - σ e y‖ = 2 C_x * (⟪e, y⟫ / ‖e‖)`!
  -- Wait: `bVec e y ≤ ‖e‖ / ‖y‖`; on `‖y‖ ≥ ‖x‖ / 2`, `bVec e y ≤ 2 ‖e‖ / ‖x‖` (bounded, so dominated by `S.fullKernel x y`, which is integrable by `S.fullKernel_row hx0`!!);
  -- AND on `‖y‖ < ‖x‖ / 2`, `difference S.l e x y * bVec e y ≤ (2 * S.l * (‖x‖ / 2)^(-S.l - 1) * ‖y‖) * (‖e‖ / ‖y‖) = 2 * S.l * ‖e‖ * (‖x‖ / 2)^(-S.l - 1)` (BOUNDED!!),
  -- times `MovingPlanes.source E.γ E.Q S.V y / X_pot x` which is integrable on `ball 0 (‖x‖ / 2)` by `S.sourceRad_eq_source` + `hrow_int`!!
  have hKb_int : Integrable (fun y => K x y * bVec e y) (S.probV.restrict (half e)) := by
    have hKb_meas : AEStronglyMeasurable (fun y => K x y * bVec e y) (S.probV.restrict (half e)) :=
      (hK_meas.mul (bVec_measurable e)).aestronglyMeasurable
    -- Split into `ball 0 (‖x‖/2)` and `(ball 0 (‖x‖/2))ᶜ`
    have h_far : IntegrableOn (fun y => K x y * bVec e y) (half e ∩ (ball (0 : Space n) (‖x‖ / 2))ᶜ) S.probV := by
      have hfull_int : IntegrableOn (S.fullKernel x) (half e ∩ (ball (0 : Space n) (‖x‖ / 2))ᶜ) S.probV :=
        (S.fullKernel_row hx0).1.integrableOn
      refine (hfull_int.const_mul (2 * ‖e‖ / ‖x‖)).mono' (hKb_meas.mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)) ?_
      filter_upwards [ae_restrict_mem ((half_measurable e).inter measurableSet_ball.compl),
        ae_restrict_of_ae (S.probV.ae_ne x)] with y hy hyx
      have hy_half : y ∈ half e := hy.1
      have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy_half
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_ge : ‖x‖ / 2 ≤ ‖y‖ := by simpa [mem_ball_zero_iff, not_lt] using hy.2
      have hKp : 0 < K x y := conditional_pos hx hy_half (Ne.symm hyx) hl S.mass_pos hUx (S.regV.pos y hy0)
      have hbp : 0 < bVec e y := bVec_pos hy_half
      have hKle : K x y ≤ S.fullKernel x y := by
        dsimp only [K]
        rw [S.conditional_eq_sub_fullKernel hx0 hy0]
        have hσ0 : σ e y ≠ 0 := by intro h0; exact hy0 ((σ e).map_eq_zero_iff.mp h0)
        exact sub_le_self _ (S.fullKernel_nonneg_of_ne hx0 hσ0)
      have hble : bVec e y ≤ 2 * ‖e‖ / ‖x‖ := by
        unfold bVec
        calc ⟪e, y⟫_ℝ / ‖y‖ ^ 2 ≤ (‖e‖ * ‖y‖) / ‖y‖ ^ 2 :=
              div_le_div_of_nonneg_right (real_inner_le_norm e y) (sq_nonneg _)
          _ = ‖e‖ / ‖y‖ := by field_simp [hyn.ne']
          _ ≤ ‖e‖ / (‖x‖ / 2) := div_le_div_of_nonneg_left (norm_nonneg e) (by positivity) hy_ge
          _ = 2 * ‖e‖ / ‖x‖ := by ring
      rw [Real.norm_of_nonneg (mul_nonneg hKp.le hbp.le)]
      calc K x y * bVec e y ≤ S.fullKernel x y * (2 * ‖e‖ / ‖x‖) :=
            mul_le_mul hKle hble hbp.le (S.fullKernel_nonneg_of_ne hx0 hy0)
        _ = 2 * ‖e‖ / ‖x‖ * S.fullKernel x y := by ring
    have h_near : IntegrableOn (fun y => K x y * bVec e y) (half e ∩ ball (0 : Space n) (‖x‖ / 2)) S.probV := by
      have hrow_int : Integrable (fun y => riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y) volume := by
        by_contra hni
        have h0 : MovingPlanes.X S.l E.γ E.Q S.V x = 0 := integral_undef hni
        linarith
      have hsrc_ball : IntegrableOn (MovingPlanes.source E.γ E.Q S.V) (ball (0 : Space n) (‖x‖ / 2)) volume := by
        refine (hrow_int.integrableOn.const_mul ((2 * ‖x‖) ^ S.l)).mono' ?_ ?_
        · have hm : Measurable (MovingPlanes.source E.γ E.Q S.V) := by
            unfold MovingPlanes.source; have := S.regV.meas; fun_prop
          exact hm.aestronglyMeasurable.restrict
        · filter_upwards [ae_restrict_mem measurableSet_ball,
            ae_restrict_of_ae ((volume : Measure (Space n)).ae_ne 0)] with y hy hy0
          have hy' : ‖y‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hy
          have hxy_le : ‖x - y‖ ≤ 2 * ‖x‖ := by
            have := norm_sub_le x y; linarith
          have hxy_pos : 0 < ‖x - y‖ := by
            have := norm_sub_norm_le x y; linarith
          have hsrc_nn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y := by
            rw [S.sourceRad_eq_source hy0]; exact (S.sourceRad_pos (norm_pos_iff.mpr hy0)).le
          rw [Real.norm_of_nonneg hsrc_nn]
          have h1 : (2 * ‖x‖) ^ (-S.l) ≤ ‖x - y‖ ^ (-S.l) :=
            rpow_le_rpow_of_nonpos hxy_pos hxy_le (neg_nonpos.mpr hl.le)
          calc MovingPlanes.source E.γ E.Q S.V y
              = (2 * ‖x‖) ^ S.l * ((2 * ‖x‖) ^ (-S.l) * MovingPlanes.source E.γ E.Q S.V y) := by
                rw [← mul_assoc, ← rpow_add (by positivity), add_neg_cancel, rpow_zero, one_mul]
            _ ≤ (2 * ‖x‖) ^ S.l * (riesz S.l x y * MovingPlanes.source E.γ E.Q S.V y) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hsrc_nn) (by positivity)
      rw [IntegrableOn, S.probV_eq_withDensity, restrict_withDensity ((half_measurable e).inter measurableSet_ball)]
      refine (integrable_withDensity_iff_integrable_smul₀' hd_meas.aemeasurable
        (.of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S.mass_pos))
          (ENNReal.rpow_lt_top_of_nonneg (by linarith [S.ids.Q_pos]) enorm_ne_top))).mpr ?_
      let C_n : ℝ := 2 * S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) / MovingPlanes.X S.l E.γ E.Q S.V x
      have hCn_nn : 0 ≤ C_n := by unfold C_n; positivity
      refine ((hsrc_ball.mono_set inter_subset_right).const_mul C_n).mono' ?_ ?_
      · exact (hd_meas.ennreal_toReal.smul (hK_meas.mul (bVec_measurable e))).aestronglyMeasurable.restrict
      · filter_upwards [ae_restrict_mem ((half_measurable e).inter measurableSet_ball)] with y hy
        have hy_half : y ∈ half e := hy.1
        have hy_ball : ‖y‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hy.2
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy_half
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hxy_ne : x ≠ y := by intro h; subst h; linarith
        rw [smul_eq_mul, ← mul_assoc, hdens_K y hy_half]
        have hsrc_nn : 0 ≤ MovingPlanes.source E.γ E.Q S.V y := by
          rw [S.sourceRad_eq_source hy0]; exact (S.sourceRad_pos hyn).le
        have hdiff_pos : 0 < difference S.l e x y := kernel_pos hl hx hy_half hxy_ne
        have hbp : 0 < bVec e y := bVec_pos hy_half
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (mul_nonneg hdiff_pos.le hsrc_nn) hXpos.le) hbp.le)]
        -- MVT on the segment `[y, σ e y] ⊆ ball 0 (‖x‖/2)` for `v ↦ ‖x - v‖ ^ (-S.l)`!
        have hdiff_le : difference S.l e x y ≤ 2 * S.l * (‖x‖ / 2) ^ (-S.l - 1) * ‖y‖ := by
          have hmvt := (convex_ball (0 : Space n) (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
            (f := fun v : Space n => ‖x - v‖ ^ (-S.l)) (C := S.l * (‖x‖ / 2) ^ (-S.l - 1))
            (fun v hv => by
              have hv' : ‖v‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hv
              have hxv : x - v ≠ 0 := norm_pos_iff.mp (by have := norm_sub_norm_le x v; linarith)
              exact ((Scout3.hasFDerivAt_norm_rpow_of_ne (-S.l) hxv).comp v
                ((hasFDerivAt_const x v).sub (hasFDerivAt_id v))).differentiableAt)
            (fun v hv => by
              have hv' : ‖v‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hv
              have hd : ‖x‖ / 2 ≤ ‖x - v‖ := by have := norm_sub_norm_le x v; linarith
              have hxv : x - v ≠ 0 := norm_pos_iff.mp (by linarith)
              have hfd : HasFDerivAt (fun w : Space n => ‖x - w‖ ^ (-S.l))
                  ((fderiv ℝ (fun u : Space n => ‖u‖ ^ (-S.l)) (x - v)).comp
                    (-ContinuousLinearMap.id ℝ (Space n))) v := by
                have h1 : HasFDerivAt (fun w : Space n => x - w) (-ContinuousLinearMap.id ℝ (Space n)) v := by
                  have h := (hasFDerivAt_const (𝕜 := ℝ) x v).sub (hasFDerivAt_id (𝕜 := ℝ) v)
                  rw [zero_sub] at h
                  exact h
                exact ((Scout3.hasFDerivAt_norm_rpow_of_ne (-S.l) hxv).differentiableAt.hasFDerivAt).comp v h1
              rw [hfd.fderiv]
              calc ‖(fderiv ℝ (fun u : Space n => ‖u‖ ^ (-S.l)) (x - v)).comp
                      (-ContinuousLinearMap.id ℝ (Space n))‖
                  ≤ ‖fderiv ℝ (fun u : Space n => ‖u‖ ^ (-S.l)) (x - v)‖ *
                      ‖-ContinuousLinearMap.id ℝ (Space n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ ‖fderiv ℝ (fun u : Space n => ‖u‖ ^ (-S.l)) (x - v)‖ * 1 := by
                    rw [norm_neg]
                    exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
                _ = S.l * ‖x - v‖ ^ (-S.l - 1) := by
                    rw [mul_one, Scout3.norm_fderiv_norm_rpow_of_ne (-S.l) hxv, abs_neg, abs_of_pos hl]
                _ ≤ S.l * (‖x‖ / 2) ^ (-S.l - 1) :=
                    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hd (by linarith)) hl.le)
            (show σ e y ∈ ball (0 : Space n) (‖x‖ / 2) by
              simpa [mem_ball_zero_iff, (σ e).norm_map] using hy_ball)
            hy.2
          have hnorm_sub : ‖y - σ e y‖ ≤ 2 * ‖y‖ := by
            calc ‖y - σ e y‖ ≤ ‖y‖ + ‖σ e y‖ := norm_sub_le y (σ e y)
              _ = 2 * ‖y‖ := by rw [(σ e).norm_map]; ring
          calc difference S.l e x y ≤ ‖riesz S.l x y - riesz S.l x (σ e y)‖ := le_abs_self _
            _ ≤ S.l * (‖x‖ / 2) ^ (-S.l - 1) * ‖y - σ e y‖ := hmvt
            _ ≤ S.l * (‖x‖ / 2) ^ (-S.l - 1) * (2 * ‖y‖) :=
                mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
            _ = 2 * S.l * (‖x‖ / 2) ^ (-S.l - 1) * ‖y‖ := by ring
        have hble : bVec e y ≤ ‖e‖ / ‖y‖ := by
          unfold bVec
          calc ⟪e, y⟫_ℝ / ‖y‖ ^ 2 ≤ (‖e‖ * ‖y‖) / ‖y‖ ^ 2 :=
                div_le_div_of_nonneg_right (real_inner_le_norm e y) (sq_nonneg _)
            _ = ‖e‖ / ‖y‖ := by field_simp [hyn.ne']
        have hprod : difference S.l e x y * bVec e y ≤ 2 * S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) := by
          calc difference S.l e x y * bVec e y
              ≤ (2 * S.l * (‖x‖ / 2) ^ (-S.l - 1) * ‖y‖) * (‖e‖ / ‖y‖) :=
                mul_le_mul hdiff_le hble hbp.le (by positivity)
            _ = 2 * S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) := by field_simp [hyn.ne']
        unfold C_n
        calc difference S.l e x y * MovingPlanes.source E.γ E.Q S.V y / MovingPlanes.X S.l E.γ E.Q S.V x * bVec e y
            = (difference S.l e x y * bVec e y) * (MovingPlanes.source E.γ E.Q S.V y / MovingPlanes.X S.l E.γ E.Q S.V x) := by ring
          _ ≤ (2 * S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1)) *
                (MovingPlanes.source E.γ E.Q S.V y / MovingPlanes.X S.l E.γ E.Q S.V x) :=
              mul_le_mul_of_nonneg_right hprod (div_nonneg hsrc_nn hXpos.le)
          _ = 2 * S.l * ‖e‖ * (‖x‖ / 2) ^ (-S.l - 1) / MovingPlanes.X S.l E.γ E.Q S.V x *
                MovingPlanes.source E.γ E.Q S.V y := by ring
    have hunion : half e = (half e ∩ ball (0 : Space n) (‖x‖ / 2)) ∪
        (half e ∩ (ball (0 : Space n) (‖x‖ / 2))ᶜ) := by
      ext y; simp
    rw [← IntegrableOn, hunion]
    exact h_near.union h_far
  -- Strict positivity of `applyK (S.probV.restrict (half e)) K (bVec e) x`
  have hKb_pos : 0 < applyK (S.probV.restrict (half e)) K (bVec e) x := by
    have hK_pos_ae : ∀ᵐ y ∂S.probV.restrict (half e), 0 < K x y := by
      filter_upwards [ae_restrict_mem (half_measurable e), (S.probV.restrict (half e)).ae_ne x] with y hy hyx
      exact conditional_pos hx hy (Ne.symm hyx) hl S.mass_pos hUx
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))
    have hb_pos_ae : ∀ᵐ y ∂S.probV.restrict (half e), 0 < bVec e y :=
      (ae_restrict_mem (half_measurable e)).mono fun y hy => bVec_pos hy
    have hne : ¬ bVec e =ᵐ[S.probV.restrict (half e)] 0 := by
      intro h0
      have : (ae (S.probV.restrict (half e))).NeBot :=
        ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (S.probV_half_ne_zero he))
      obtain ⟨_, hp, hz⟩ := (hb_pos_ae.and h0).exists
      exact hp.ne' hz
    exact OddReflection.integral_positive hK_pos_ae (hb_pos_ae.mono fun _ h => h.le) hne hKb_int
  -- Split the integral `hsum_eq`!
  have hsplit_int : (∫ y in half e, K x y * (E.γ * bVec e y + E.Q * score S.V e y) ∂S.probV) =
      E.Q * applyK (S.probV.restrict (half e)) K (score S.V e) x +
      E.γ * applyK (S.probV.restrict (half e)) K (bVec e) x := by
    have h1 : (fun y => K x y * (E.γ * bVec e y + E.Q * score S.V e y)) =
        fun y => E.γ * (K x y * bVec e y) + E.Q * (K x y * score S.V e y) := by
      funext y; ring
    rw [h1, integral_add (hKb_int.const_mul E.γ) (hKY_int.const_mul E.Q),
      integral_const_mul, integral_const_mul, add_comm]
    rfl
  refine ⟨hscore_pos, hb_pos, hKb_pos, hKY_int, hKb_int, ?_⟩
  rw [hscore_split, ← hsum_eq, hsplit_int]

/-- **Score positivity and weighted score identity (right):** symmetric form via `S.swap`. -/
lemma score_identity_right {e y : Space n} (hy : y ∈ half e) :
    0 < score S.V e y ∧
    0 < bVec e y ∧
    0 < applyK (S.probU.restrict (half e))
      (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (bVec e) y ∧
    Integrable (fun x => flip (conditional S.l E.β E.γ S.mass S.U S.V e) y x * score S.U e x)
      (S.probU.restrict (half e)) ∧
    Integrable (fun x => flip (conditional S.l E.β E.γ S.mass S.U S.V e) y x * bVec e x)
      (S.probU.restrict (half e)) ∧
    score S.V e y = E.γ * bVec e y +
      (E.P * applyK (S.probU.restrict (half e))
        (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (score S.U e) y +
       E.β * applyK (S.probU.restrict (half e))
        (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (bVec e) y) := by
  have h := S.swap.score_identity_left hy
  have hflip : ∀ x, conditional S.swap.l (swapExp E).β (swapExp E).γ S.swap.mass S.swap.U S.swap.V e y x =
      flip (conditional S.l E.β E.γ S.mass S.U S.V e) y x :=
    fun x => (S.conditional_flip_eq_swap e x y).symm
  rw [S.swap_probV] at h
  simp only [applyK, hflip] at h
  exact h

/-- Concrete `OddReflection.WeightedSystem` on `Lp ℝ 2 S.probU` for any centered solution with
positive total weight `0 < E.β + E.γ` (valid for ALL `0 < E.α < n`!). -/
def weightedSystem (hw : 0 < E.β + E.γ) :
    OddReflection.WeightedSystem (Space n) (Lp ℝ 2 S.probU) E.P E.Q E.β E.γ where
  ker := S.linKer
  R := S.reflectIso
  twice := S.reflectIso_twice
  invariant := fun e v hv => S.linKer_invariant e v hv
  chamber := fun e he v hv hodd => by
    have := S.neZero
    have := S.probU_prob
    have := S.probV_prob
    have := S.probU_nullSingleton
    have := S.probV_nullSingleton
    have hP : 0 < E.P := S.ids.P_pos
    have hQ : 0 < E.Q := S.ids.Q_pos
    have hPQ : 0 < E.P * E.Q := mul_pos hP hQ
    have hsqPQ : 0 < Real.sqrt (E.P * E.Q) := Real.sqrt_pos.mpr hPQ
    let μh : Measure (Space n) := S.probU.restrict (half e)
    let νh : Measure (Space n) := S.probV.restrict (half e)
    let K := conditional S.l E.β E.γ S.mass S.U S.V e
    let X := score S.U e
    let Y := score S.V e
    let b := bVec e
    let w : Lp ℝ 2 S.probV := (S.fullOp†) v
    let k : Space n → ℝ := fun y => Real.sqrt (E.P * E.Q) * w y
    have hv_eq : v = (E.P * E.Q) • S.fullOp w := S.mem_linKer_iff.mp hv
    have hw_odd : S.reflectIsoV e w = -w := by
      dsimp only [w]
      rw [S.reflectIsoV_fullOp_adj, hodd, map_neg]
    have hv_odd_ae : ∀ᵐ x ∂S.probU, v (σ e x) = -v x := by
      filter_upwards [S.reflectIso_ae e v, Lp.coeFn_neg v] with x hx1 hx2
      rw [hodd] at hx1; exact hx1.symm.trans hx2
    have hw_odd_ae : ∀ᵐ y ∂S.probV, w (σ e y) = -w y := by
      filter_upwards [S.reflectIsoV_ae e w, Lp.coeFn_neg w] with y hy1 hy2
      rw [hw_odd] at hy1; exact hy1.symm.trans hy2
    have hk_odd_ae : ∀ᵐ y ∂S.probV, k (σ e y) = -k y :=
      hw_odd_ae.mono fun y hy => by dsimp only [k]; rw [hy]; ring
    -- Norm identity: `‖v‖² = (E.P * E.Q) * ‖w‖²`
    have hnorm_vw : ‖v‖ ^ 2 = (E.P * E.Q) * ‖w‖ ^ 2 := by
      have h1 : ⟪v, v⟫_ℝ = (E.P * E.Q) * ⟪S.fullOp w, v⟫_ℝ := by
        calc ⟪v, v⟫_ℝ = ⟪(E.P * E.Q) • S.fullOp w, v⟫_ℝ := by rw [← hv_eq]
          _ = (E.P * E.Q) * ⟪S.fullOp w, v⟫_ℝ := real_inner_smul_left _ _ _
      rw [real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        show (S.fullOp†) v = w from rfl, real_inner_self_eq_norm_sq] at h1
      exact h1
    have hv_sq_int : Integrable (fun x => v x ^ 2) S.probU := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).integrable_sq
    have hw_sq_int : Integrable (fun y => w y ^ 2) S.probV := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
    have hk_sq_int_full : Integrable (fun y => k y ^ 2) S.probV := by
      have : (fun y => k y ^ 2) = fun y => (E.P * E.Q) * w y ^ 2 := by
        funext y; dsimp only [k]; rw [mul_pow, Real.sq_sqrt hPQ.le]
      rw [this]; exact hw_sq_int.const_mul (E.P * E.Q)
    have hmass : (∫ y, k y ^ 2 ∂νh) = ‖v‖ ^ 2 / 2 := by
      have heven : ∀ᵐ y ∂S.probV, k (σ e y) ^ 2 = k y ^ 2 :=
        hk_odd_ae.mono fun y hy => by rw [hy, neg_sq]
      rw [integral_half_of_even (S.mp_reflectV e) (S.probV_hyperplane_zero he) hk_sq_int_full heven]
      have hfull : (∫ y, k y ^ 2 ∂S.probV) = ‖v‖ ^ 2 := by
        have hrew : (fun y => k y ^ 2) = fun y => (E.P * E.Q) * w y ^ 2 := by
          funext y; dsimp only [k]; rw [mul_pow, Real.sq_sqrt hPQ.le]
        rw [hrew, integral_const_mul, hnorm_vw]
        congr 1
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq]
      rw [hfull]
    -- Representation of `applyK νh K k`: equals `(√(PQ))⁻¹ * v` a.e. on `μh`!
    have hrow_k : ∀ᵐ x ∂μh, Integrable (fun y => K x y * k y) νh ∧
        applyK νh K k x = (Real.sqrt (E.P * E.Q))⁻¹ * v x := by
      have hv_ae : ∀ᵐ x ∂S.probU, v x = (E.P * E.Q) * (S.fullOp w) x := by
        have hsm := Lp.coeFn_smul (E.P * E.Q) (S.fullOp w)
        filter_upwards [hsm] with x hx
        conv_lhs => rw [hv_eq]
        simpa [smul_eq_mul] using hx
      filter_upwards [ae_restrict_mem (half_measurable e),
        ae_restrict_of_ae (S.fullOp_represents w),
        ae_restrict_of_ae hv_ae] with x hx hrep hvx
      have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
      have hi_k : Integrable (fun y => S.fullKernel x y * k y) S.probV := by
        have : (fun y => S.fullKernel x y * k y) = fun y => Real.sqrt (E.P * E.Q) * (S.fullKernel x y * w y) := by
          funext y; dsimp only [k]; ring
        rw [this]; exact hrep.1.const_mul _
      have hi_kσ : Integrable (fun y => S.fullKernel x (σ e y) * k y) S.probV := by
        have h1 := (S.mp_reflectV e).integrable_comp_of_integrable hi_k
        refine h1.neg.congr ?_
        filter_upwards [hk_odd_ae] with y hy
        dsimp only [Function.comp_def, Pi.neg_apply]
        rw [hy]; ring
      have hi_K : Integrable (fun y => K x y * k y) νh := by
        refine (hi_k.integrableOn.sub hi_kσ.integrableOn).congr ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        dsimp only [Pi.sub_apply, K]; rw [S.conditional_eq_sub_fullKernel hx0 hy0]; ring
      have hfold : applyK νh K k x = (Real.sqrt (E.P * E.Q))⁻¹ * v x := by
        have h1 := integral_odd_fold (S.mp_reflectV e) (S.probV_hyperplane_zero he) hi_k hk_odd_ae
        have h2 : (∫ y, S.fullKernel x y * k y ∂S.probV) = Real.sqrt (E.P * E.Q) * (S.fullOp w) x := by
          have : (fun y => S.fullKernel x y * k y) = fun y => Real.sqrt (E.P * E.Q) * (S.fullKernel x y * w y) := by
            funext y; dsimp only [k]; ring
          rw [this, integral_const_mul, hrep.2]
        have h3 : (∫ y in half e, (S.fullKernel x y - S.fullKernel x (σ e y)) * k y ∂S.probV) =
            applyK νh K k x := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
          have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
          dsimp only [K]; rw [S.conditional_eq_sub_fullKernel hx0 hy0]
        rw [← h3, ← h1, h2, hvx]
        field_simp [hsqPQ.ne']
        rw [Real.sq_sqrt hPQ.le]
      exact ⟨hi_K, hfold⟩
    have himage_int : Integrable (fun x => applyK νh K k x ^ 2) μh := by
      refine (hv_sq_int.integrableOn.const_mul (E.P * E.Q)⁻¹).congr ?_
      filter_upwards [hrow_k] with x hx
      rw [hx.2, mul_pow, inv_pow, Real.sq_sqrt hPQ.le]
    have himage_eq : E.P * E.Q * (∫ x, applyK νh K k x ^ 2 ∂μh) = ‖v‖ ^ 2 / 2 := by
      have heq_int : (∫ x, applyK νh K k x ^ 2 ∂μh) = (E.P * E.Q)⁻¹ * ∫ x in half e, v x ^ 2 ∂S.probU := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hrow_k.mono fun x hx => ?_)
        dsimp only
        rw [hx.2, mul_pow, inv_pow, Real.sq_sqrt hPQ.le]
      rw [heq_int, ← mul_assoc, mul_inv_cancel₀ hPQ.ne', one_mul]
      have heven : ∀ᵐ x ∂S.probU, v (σ e x) ^ 2 = v x ^ 2 :=
        hv_odd_ae.mono fun x hx => by rw [hx, neg_sq]
      rw [integral_half_of_even (S.mp_reflectU e) (S.probU_hyperplane_zero he) hv_sq_int heven]
      congr 1
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    -- Measurable versions of `X`, `Y`, `k` on `half e` for Tonelli (`lintegral_lintegral_swap`)
    have hX_meas : Measurable ((half e).indicator X) :=
      ((S.score_continuousOn e).measurable_of_countable_compl (by simp)).indicator (half_measurable e)
    have hY_meas : Measurable ((half e).indicator Y) :=
      ((S.swap.score_continuousOn e).measurable_of_countable_compl (by simp)).indicator (half_measurable e)
    let wm : Space n → ℝ := (Lp.aestronglyMeasurable w).mk w
    have hwm_meas : Measurable wm := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
    have hwm_ae : (w : Space n → ℝ) =ᵐ[S.probV] wm := (Lp.aestronglyMeasurable w).ae_eq_mk
    let km : Space n → ℝ := fun y => Real.sqrt (E.P * E.Q) * wm y
    have hkm_meas : Measurable km := measurable_const.mul hwm_meas
    have hkm_ae : k =ᵐ[νh] km :=
      (ae_restrict_of_ae hwm_ae).mono fun y hy => by dsimp only [k, km]; rw [hy]
    -- `rhs` integrability: `0 ≤ applyK μh (flip K) X y * (k y ^ 2 / Y y) ≤ E.P⁻¹ * k y ^ 2`
    have hflipK_meas : Measurable (Function.uncurry (flip K)) :=
      (S.conditional_measurable e).comp measurable_swap
    have hflipX_meas : StronglyMeasurable (fun y => applyK μh (flip K) X y) := by
      have hrew : (fun y => applyK μh (flip K) X y) =
          fun y => ∫ x, flip K y x * ((half e).indicator X x) ∂μh := by
        funext y
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
        rw [indicator_of_mem hx]
      rw [hrew]
      exact (hflipK_meas.mul (hX_meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    have hrhs_int : Integrable (fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y)) νh := by
      have hquot_aem : AEStronglyMeasurable (fun y => k y ^ 2 / Y y) νh :=
        ((hkm_meas.pow_const 2).div hY_meas).aestronglyMeasurable.congr
          ((hkm_ae.symm.and (ae_restrict_mem (half_measurable e))).mono fun y hy => by
            dsimp only [Pi.div_apply]; rw [hy.1, indicator_of_mem hy.2])
      have hmeas : AEStronglyMeasurable (fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y)) νh :=
        hflipX_meas.aestronglyMeasurable.mul hquot_aem
      refine (hk_sq_int_full.integrableOn.const_mul E.P⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
      have hr := S.score_identity_right hy
      have hYp : 0 < Y y := hr.1
      have hK_nn : 0 ≤ applyK μh (flip K) X y := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
        exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
      have hlt := OddReflection.score_strict E.admissible.right E.admissible.left
        (add_comm E.β E.γ ▸ hw) hr.2.1 hr.2.2.1 hr.2.2.2.2.2
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (div_nonneg (sq_nonneg _) hYp.le))]
      have hle : applyK μh (flip K) X y ≤ E.P⁻¹ * Y y := by
        rw [← div_eq_inv_mul, le_div_iff₀' hP]
        exact hlt.le
      calc applyK μh (flip K) X y * (k y ^ 2 / Y y)
          ≤ (E.P⁻¹ * Y y) * (k y ^ 2 / Y y) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hYp.le)
        _ = E.P⁻¹ * k y ^ 2 := by field_simp [hYp.ne']
    -- One-shot Tonelli for `row.2.2`, `lhs`, and `transfer`!
    let F : Space n × Space n → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ((half e).indicator X p.1 * K p.1 p.2 * (km p.2 ^ 2 / (half e).indicator Y p.2))
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (((hX_meas.comp measurable_fst).mul (S.conditional_measurable e)).mul
          ((hkm_meas.comp measurable_snd |>.pow_const 2).div (hY_meas.comp measurable_snd)))
    have htonelli : (∫⁻ x, ∫⁻ y, F (x, y) ∂νh ∂μh) = ∫⁻ y, ∫⁻ x, F (x, y) ∂μh ∂νh :=
      lintegral_lintegral_swap hF_meas.aemeasurable
    have hrhs_lint : (∫⁻ y, ∫⁻ x, F (x, y) ∂μh ∂νh) =
        ENNReal.ofReal (∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh) := by
      have hinner : ∀ᵐ y ∂νh, (∫⁻ x, F (x, y) ∂μh) =
          ENNReal.ofReal (applyK μh (flip K) X y * (k y ^ 2 / Y y)) := by
        filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
        have hr := S.score_identity_right hy
        have hYp : 0 < Y y := hr.1
        have hc_nn : 0 ≤ k y ^ 2 / Y y := div_nonneg (sq_nonneg _) hYp.le
        have hcongr : (∫⁻ x, F (x, y) ∂μh) =
            ∫⁻ x, ENNReal.ofReal (flip K y x * X x) * ENNReal.ofReal (k y ^ 2 / Y y) ∂μh := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
          dsimp only [F, flip]
          rw [indicator_of_mem hx, indicator_of_mem hy, ← hky, ← ENNReal.ofReal_mul' hc_nn]
          congr 1; ring
        have hmeas_x : AEMeasurable (fun x => ENNReal.ofReal (flip K y x * X x)) μh :=
          (ENNReal.measurable_ofReal.comp
            ((hflipK_meas.comp ((measurable_const (a := y)).prodMk measurable_id)).mul hX_meas)).aemeasurable.congr
            ((ae_restrict_mem (half_measurable e)).mono fun x hx => by
              dsimp only [Pi.mul_apply, Function.comp_def, Function.uncurry, id_eq]; rw [indicator_of_mem hx])
        rw [hcongr, lintegral_mul_const'' _ hmeas_x]
        have hnn_x : 0 ≤ᵐ[μh] fun x => flip K y x * X x := by
          filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
          exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
            (S.regU.pos x (by intro h0; simp [half, h0] at hx))
            (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hr.2.2.2.1 hnn_x, ← ENNReal.ofReal_mul' hc_nn]
        rfl
      rw [lintegral_congr_ae hinner]
      have hrhs_nn : 0 ≤ᵐ[νh] fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hK_nn : 0 ≤ applyK μh (flip K) X y := by
          refine integral_nonneg_of_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
          exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
            (S.regU.pos x (by intro h0; simp [half, h0] at hx))
            (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
        exact mul_nonneg hK_nn (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
      exact (ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn).symm
    have hlhs_fin : (∫⁻ x, ∫⁻ y, F (x, y) ∂νh ∂μh) < ∞ := by
      rw [htonelli, hrhs_lint]; exact ENNReal.ofReal_lt_top
    have hrow_sq : ∀ᵐ x ∂μh, Integrable (fun y => K x y * (k y ^ 2 / Y y)) νh := by
      have hmeas_int : Measurable (fun x => ∫⁻ y, F (x, y) ∂νh) := hF_meas.lintegral_prod_right'
      filter_upwards [ae_restrict_mem (half_measurable e), ae_lt_top hmeas_int hlhs_fin.ne] with x hx hfin
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have hK_meas : Measurable (K x) := (S.conditional_measurable e).comp (measurable_const.prodMk measurable_id)
      have hquot_aem : AEStronglyMeasurable (fun y => k y ^ 2 / Y y) νh :=
        ((hkm_meas.pow_const 2).div hY_meas).aestronglyMeasurable.congr
          ((hkm_ae.symm.and (ae_restrict_mem (half_measurable e))).mono fun y hy => by
            dsimp only [Pi.div_apply]; rw [hy.1, indicator_of_mem hy.2])
      have haesm : AEStronglyMeasurable (fun y => K x y * (k y ^ 2 / Y y)) νh :=
        hK_meas.aestronglyMeasurable.mul hquot_aem
      refine ⟨haesm, ?_⟩
      rw [HasFiniteIntegral]
      have hfac : ENNReal.ofReal (X x) * (∫⁻ y, ‖K x y * (k y ^ 2 / Y y)‖ₑ ∂νh) =
          ∫⁻ y, F (x, y) ∂νh := by
        rw [← lintegral_const_mul'' _ haesm.enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, hkm_ae] with y hy hyx hky
        have hKp : 0 < K x y := conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))
        have hYp : 0 < Y y := (S.score_identity_right hy).1
        dsimp only [F]
        rw [indicator_of_mem hx, indicator_of_mem hy, ← hky,
          Real.enorm_eq_ofReal (mul_nonneg hKp.le (div_nonneg (sq_nonneg _) hYp.le)),
          ← ENNReal.ofReal_mul hXp.le]
        congr 1; ring
      have hXp_ne : ENNReal.ofReal (X x) ≠ 0 := (ENNReal.ofReal_pos.mpr hXp).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hXp_ne] at hfac
      exact hfin.ne hfac.symm
    have hlhs_lint : (∫⁻ x, ENNReal.ofReal (X x * applyK νh K (fun y => k y ^ 2 / Y y) x) ∂μh) =
        ENNReal.ofReal (∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh) := by
      rw [← hrhs_lint, ← htonelli]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), hrow_sq] with x hx hri
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have hnn_y : 0 ≤ᵐ[νh] fun y => K x y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
        exact mul_nonneg (conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le
          (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
      dsimp only [applyK]
      have hmeas_of : AEMeasurable (fun y => ENNReal.ofReal (K x y * (k y ^ 2 / Y y))) νh :=
        ENNReal.measurable_ofReal.comp_aemeasurable hri.1.aemeasurable
      rw [ENNReal.ofReal_mul hXp.le, ofReal_integral_eq_lintegral_ofReal hri hnn_y,
        ← lintegral_const_mul'' _ hmeas_of]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
      dsimp only [F]
      rw [indicator_of_mem hx, indicator_of_mem hy, ← hky, ← ENNReal.ofReal_mul hXp.le]
      congr 1; ring
    have hlhs_aesm : AEStronglyMeasurable (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) μh := by
      have h1 : StronglyMeasurable (fun x => ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh) :=
        ((S.conditional_measurable e).mul
          ((hkm_meas.comp measurable_snd |>.pow_const 2).div (hY_meas.comp measurable_snd))).stronglyMeasurable.integral_prod_right'
      have h2 : (fun x => applyK νh K (fun y => k y ^ 2 / Y y) x) =
          fun x => ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh := by
        funext x
        dsimp only [applyK]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), hkm_ae] with y hy hky
        rw [indicator_of_mem hy, hky]
      have h2' : (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) =
          fun x => X x * ∫ y, K x y * (km y ^ 2 / (half e).indicator Y y) ∂νh := by
        funext x; rw [congrFun h2 x]
      rw [h2']
      exact (hX_meas.aestronglyMeasurable.restrict.congr
        ((ae_restrict_mem (half_measurable e)).mono fun x hx => indicator_of_mem hx X)).mul
        h1.aestronglyMeasurable
    have hlhs_nn : 0 ≤ᵐ[μh] fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x := by
      filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
      refine mul_nonneg (S.score_identity_left hx).1.le (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
      exact mul_nonneg (conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
        (S.regU.pos x (by intro h0; simp [half, h0] at hx))
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le
        (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
    have hlhs_int : Integrable (fun x => X x * applyK νh K (fun y => k y ^ 2 / Y y) x) μh := by
      refine ⟨hlhs_aesm, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ x, ‖X x * applyK νh K (fun y => k y ^ 2 / Y y) x‖ₑ ∂μh) =
          ∫⁻ x, ENNReal.ofReal (X x * applyK νh K (fun y => k y ^ 2 / Y y) x) ∂μh :=
        lintegral_congr_ae (hlhs_nn.mono fun x hx => Real.enorm_eq_ofReal hx)
      rw [hcongr, hlhs_lint]
      exact ENNReal.ofReal_lt_top
    have htransfer : (∫ x, X x * applyK νh K (fun y => k y ^ 2 / Y y) x ∂μh) =
        ∫ y, applyK μh (flip K) X y * (k y ^ 2 / Y y) ∂νh := by
      have hof := ofReal_integral_eq_lintegral_ofReal hlhs_int hlhs_nn
      rw [hlhs_lint] at hof
      have hrhs_nn : 0 ≤ᵐ[νh] fun y => applyK μh (flip K) X y * (k y ^ 2 / Y y) := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        refine mul_nonneg (integral_nonneg_of_ae ?_) (div_nonneg (sq_nonneg _) (S.score_identity_right hy).1.le)
        filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with x hx hxy
        exact mul_nonneg (conditional_pos hx hy hxy S.l_pos S.mass_pos
          (S.regU.pos x (by intro h0; simp [half, h0] at hx))
          (S.regV.pos y (by intro h0; simp [half, h0] at hy))).le (S.score_identity_left hx).1.le
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hlhs_nn)
        (integral_nonneg_of_ae hrhs_nn)).mp hof
    refine ⟨Space n, inferInstance, μh, νh, K, X, Y, b, k, ?_, hmass, himage_eq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk_sq_int_full.integrableOn, himage_int, hlhs_int, hrhs_int, htransfer⟩
    · filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
      filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
      exact conditional_pos hx hy (Ne.symm hyx) S.l_pos S.mass_pos
        (S.regU.pos x (by intro h0; simp [half, h0] at hx))
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))
    · exact (ae_restrict_mem (half_measurable e)).mono fun x hx => (S.score_identity_left hx).1
    · exact (ae_restrict_mem (half_measurable e)).mono fun y hy => (S.score_identity_right hy).1
    · exact (ae_restrict_mem (half_measurable e)).mono fun x hx =>
        let h := S.score_identity_left hx; ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    · exact (ae_restrict_mem (half_measurable e)).mono fun y hy =>
        let h := S.score_identity_right hy; ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    · filter_upwards [ae_restrict_mem (half_measurable e), hrow_k, hrow_sq] with x hx hrk hrsq
      exact ⟨hrk.1, (S.score_identity_left hx).2.2.2.1, hrsq⟩

/-- Every element of `S.linKer` is reflection-invariant (radial) whenever `0 < E.β + E.γ`,
valid for ALL `0 < E.α < n`. -/
theorem linKer_radial_of_weighted (hw : 0 < E.β + E.γ) {v : Lp ℝ 2 S.probU} (hv : v ∈ S.linKer) :
    OddReflection.Radial S.reflectIso v :=
  OddReflection.weighted_radial (S.weightedSystem hw) S.ids.P_pos S.ids.Q_pos
    E.admissible.left E.admissible.right hw hv

end CenteredSolution

/-- **Concrete weighted non-radial nondegeneracy (discharging `Global.weighted_nondegeneracy`):**
For any positive total weight `0 < E.β + E.γ`, `E.α ≤ 2`, and centered solution `S` whose radial
second eigenvalue hits the critical threshold `E.P * E.Q * (S.radialData hα).second = 1`,
the third radial eigenvalue is strictly below threshold and the full linearized kernel `S.linKer`
is 1-dimensional, spanned by the dilation mode `S.dilationMode`. -/
theorem weighted_nondegeneracy_concrete (E : Exponents n) (hw : 0 < E.β + E.γ) (hα : E.α ≤ 2)
    (S : CenteredSolution E) (hm : E.P * E.Q * (S.radialData hα).second = 1) :
    E.P * E.Q * (S.radialData hα).third < 1 ∧
    S.linKer = ℝ ∙ S.dilationMode ∧
    Module.finrank ℝ S.linKer = 1 :=
  Global.weighted_nondegeneracy S.ids.P_pos S.ids.Q_pos E.admissible.left E.admissible.right
    hw hm (S.weightedSystem hw) (S.radialSector hα)

end ConcreteNonRadialNondegeneracy

/-! ### Section 4B: Concrete Unweighted Non-Radial Nondegeneracy (`E.β = 0, E.γ = 0`) -/

section ConcreteUnweightedNondegeneracy

open scoped InnerProduct

variable {n : ℕ}

/-- Exact polar-coordinate integral of `‖y‖ ^ p` on `ball (0 : Space n) R` for `p > -n`. -/
private lemma integral_ball_rpow [NeZero n] {p R : ℝ} (hp : -(n : ℝ) < p) (hR : 0 < R) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ p) (ball (0 : Space n) R) volume ∧
      (∫ y in ball (0 : Space n) R, ‖y‖ ^ p) =
        (SecantSpectrum.surface n).real univ * (R ^ (p + (n : ℝ)) / (p + (n : ℝ))) := by
  have hsurf_ne : SecantSpectrum.surface n univ ≠ ∞ := by
    rw [SecantSpectrum.surface, Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne
  have hsurf_pos : 0 < (SecantSpectrum.surface n).real univ :=
    SecantSpectrum.surface_pos (NeZero.pos n)
  have hpn : 0 < p + (n : ℝ) := by linarith
  have hint1d : IntegrableOn (fun r : ℝ => r ^ (p + (n : ℝ) - 1)) (Ioo (0 : ℝ) R) volume := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (r := p + (n : ℝ) - 1) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at h1
    exact h1
  have hval1d : (∫ r in Ioo (0 : ℝ) R, r ^ (p + (n : ℝ) - 1)) = R ^ (p + (n : ℝ)) / (p + (n : ℝ)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by linarith)),
      show p + (n : ℝ) - 1 + 1 = p + (n : ℝ) by ring, Real.zero_rpow hpn.ne', sub_zero]
  have hlint : (∫⁻ y in ball (0 : Space n) R, ENNReal.ofReal (‖y‖ ^ p)) =
      ENNReal.ofReal ((SecantSpectrum.surface n).real univ * (R ^ (p + (n : ℝ)) / (p + (n : ℝ)))) := by
    rw [← lintegral_indicator measurableSet_ball]
    have hF_meas : Measurable ((ball (0 : Space n) R).indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_ball
    rw [lintegral_polar hF_meas]
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) *
          (∫⁻ θ : SecantSpectrum.Directions n,
            (ball (0 : Space n) R).indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n))
              ∂SecantSpectrum.surface n) =
        (Ioo (0 : ℝ) R).indicator (fun r => SecantSpectrum.surface n univ *
          ENNReal.ofReal (r ^ (p + (n : ℝ) - 1))) r := fun r hr => by
      have hr0 : 0 < r := hr
      by_cases hlt : r < R
      · have hmem : r ∈ Ioo (0 : ℝ) R := ⟨hr0, hlt⟩
        rw [indicator_of_mem hmem]
        have hconst : ∀ θ : SecantSpectrum.Directions n,
            (ball (0 : Space n) R).indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n)) =
              ENNReal.ofReal (r ^ p) := fun θ => by
          have hnorm : ‖r • (θ : Space n)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, show ‖(θ : Space n)‖ = 1 by simp, mul_one]
          have hmb : r • (θ : Space n) ∈ ball (0 : Space n) R := by
            simpa [mem_ball_zero_iff, hnorm] using hlt
          rw [indicator_of_mem hmb, hnorm]
        simp_rw [hconst]
        rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
          mul_comm _ (SecantSpectrum.surface n univ)]
        congr 2
        rw [← rpow_natCast r (n - 1), ← rpow_add hr0, Nat.cast_sub NeZero.one_le, Nat.cast_one]
        congr 1; ring
      · have hnot : r ∉ Ioo (0 : ℝ) R := fun h => hlt h.2
        rw [indicator_of_notMem hnot]
        have hzero : ∀ θ : SecantSpectrum.Directions n,
            (ball (0 : Space n) R).indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n)) = 0 := fun θ => by
          have hnorm : ‖r • (θ : Space n)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, show ‖(θ : Space n)‖ = 1 by simp, mul_one]
          have hnb : r • (θ : Space n) ∉ ball (0 : Space n) R := by
            simpa [mem_ball_zero_iff, hnorm] using hlt
          exact indicator_of_notMem hnb _
        simp_rw [hzero]; simp
    have hm_r : Measurable (fun a : ℝ => ENNReal.ofReal (a ^ (p + (n : ℝ) - 1))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [setLIntegral_congr_fun measurableSet_Ioi hrad, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      show Ioo (0 : ℝ) R ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) R by ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; tauto,
      lintegral_const_mul _ hm_r,
      ← ofReal_integral_eq_lintegral_ofReal hint1d
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => rpow_nonneg hr.1.le _),
      hval1d, ← ENNReal.ofReal_toReal hsurf_ne, ← Measure.real_def, ← ENNReal.ofReal_mul hsurf_pos.le]
  have hint : IntegrableOn (fun y : Space n => ‖y‖ ^ p) (ball (0 : Space n) R) volume := by
    refine ⟨(by fun_prop : Measurable (fun y : Space n => ‖y‖ ^ p)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ y in ball (0 : Space n) R, ‖‖y‖ ^ p‖ₑ) =
        ∫⁻ y in ball (0 : Space n) R, ENNReal.ofReal (‖y‖ ^ p) :=
      lintegral_congr fun y => Real.enorm_eq_ofReal (rpow_nonneg (norm_nonneg _) _)
    rw [hcongr, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y => rpow_nonneg (norm_nonneg _) _)
  rw [hlint] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg hsurf_pos.le (div_nonneg (rpow_nonneg hR.le _) hpn.le))).mp hof

/-- Exact polar-coordinate integral of `‖y‖ ^ p` on the annulus `{y | R₁ < ‖y‖ ∧ ‖y‖ ≤ R₂}`. -/
private lemma integral_annulus_rpow [NeZero n] {p R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂)
    (hp : p + (n : ℝ) ≠ 0) :
    IntegrableOn (fun y : Space n => ‖y‖ ^ p) {y : Space n | R₁ < ‖y‖ ∧ ‖y‖ ≤ R₂} volume ∧
      (∫ y in {y : Space n | R₁ < ‖y‖ ∧ ‖y‖ ≤ R₂}, ‖y‖ ^ p) =
        (SecantSpectrum.surface n).real univ * ((R₂ ^ (p + (n : ℝ)) - R₁ ^ (p + (n : ℝ))) / (p + (n : ℝ))) := by
  have hsurf_ne : SecantSpectrum.surface n univ ≠ ∞ := by
    rw [SecantSpectrum.surface, Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne
  have hsurf_pos : 0 < (SecantSpectrum.surface n).real univ :=
    SecantSpectrum.surface_pos (NeZero.pos n)
  let A : Set (Space n) := {y : Space n | R₁ < ‖y‖ ∧ ‖y‖ ≤ R₂}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have h0_not_mem : (0 : ℝ) ∉ uIcc R₁ R₂ := by
    rw [uIcc_of_le h12, mem_Icc]; push Not; intro h; linarith
  have hint1d : IntegrableOn (fun r : ℝ => r ^ (p + (n : ℝ) - 1)) (Ioc R₁ R₂) volume := by
    have hc : ContinuousOn (fun r : ℝ => r ^ (p + (n : ℝ) - 1)) (Icc R₁ R₂) :=
      continuousOn_id.rpow_const fun r hr => Or.inl (h1.trans_le hr.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval1d : (∫ r in Ioc R₁ R₂, r ^ (p + (n : ℝ) - 1)) =
      (R₂ ^ (p + (n : ℝ)) - R₁ ^ (p + (n : ℝ))) / (p + (n : ℝ)) := by
    rw [← intervalIntegral.integral_of_le h12,
      integral_rpow (Or.inr ⟨by intro h; exact hp (by linarith), h0_not_mem⟩),
      show p + (n : ℝ) - 1 + 1 = p + (n : ℝ) by ring]
  have hval_nn : 0 ≤ (R₂ ^ (p + (n : ℝ)) - R₁ ^ (p + (n : ℝ))) / (p + (n : ℝ)) := by
    rw [← hval1d]
    exact setIntegral_nonneg measurableSet_Ioc fun r hr => rpow_nonneg (h1.trans hr.1).le _
  have hlint : (∫⁻ y in A, ENNReal.ofReal (‖y‖ ^ p)) =
      ENNReal.ofReal ((SecantSpectrum.surface n).real univ *
        ((R₂ ^ (p + (n : ℝ)) - R₁ ^ (p + (n : ℝ))) / (p + (n : ℝ)))) := by
    rw [← lintegral_indicator hA_meas]
    have hF_meas : Measurable (A.indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p))) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hA_meas
    rw [lintegral_polar hF_meas]
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) *
          (∫⁻ θ : SecantSpectrum.Directions n,
            A.indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n))
              ∂SecantSpectrum.surface n) =
        (Ioc R₁ R₂).indicator (fun r => SecantSpectrum.surface n univ *
          ENNReal.ofReal (r ^ (p + (n : ℝ) - 1))) r := fun r hr => by
      have hr0 : 0 < r := hr
      by_cases hmem : r ∈ Ioc R₁ R₂
      · rw [indicator_of_mem hmem]
        have hconst : ∀ θ : SecantSpectrum.Directions n,
            A.indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n)) =
              ENNReal.ofReal (r ^ p) := fun θ => by
          have hnorm : ‖r • (θ : Space n)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, show ‖(θ : Space n)‖ = 1 by simp, mul_one]
          have hma : r • (θ : Space n) ∈ A := by
            show R₁ < ‖r • (θ : Space n)‖ ∧ ‖r • (θ : Space n)‖ ≤ R₂
            rw [hnorm]; exact hmem
          rw [indicator_of_mem hma, hnorm]
        simp_rw [hconst]
        rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
          mul_comm _ (SecantSpectrum.surface n univ)]
        congr 2
        rw [← rpow_natCast r (n - 1), ← rpow_add hr0, Nat.cast_sub NeZero.one_le, Nat.cast_one]
        congr 1; ring
      · rw [indicator_of_notMem hmem]
        have hzero : ∀ θ : SecantSpectrum.Directions n,
            A.indicator (fun y : Space n => ENNReal.ofReal (‖y‖ ^ p)) (r • (θ : Space n)) = 0 := fun θ => by
          have hnorm : ‖r • (θ : Space n)‖ = r := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, show ‖(θ : Space n)‖ = 1 by simp, mul_one]
          have hna : r • (θ : Space n) ∉ A := by
            intro h; exact hmem (by show R₁ < r ∧ r ≤ R₂; rw [← hnorm]; exact h)
          exact indicator_of_notMem hna _
        simp_rw [hzero]; simp
    have hm_r : Measurable (fun a : ℝ => ENNReal.ofReal (a ^ (p + (n : ℝ) - 1))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [setLIntegral_congr_fun measurableSet_Ioi hrad, lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      show Ioc R₁ R₂ ∩ Ioi (0 : ℝ) = Ioc R₁ R₂ by
        ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        exact ⟨fun h => h.1, fun h => ⟨h, h1.trans h.1⟩⟩,
      lintegral_const_mul _ hm_r,
      ← ofReal_integral_eq_lintegral_ofReal hint1d
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => rpow_nonneg (h1.trans hr.1).le _),
      hval1d, ← ENNReal.ofReal_toReal hsurf_ne, ← Measure.real_def, ← ENNReal.ofReal_mul hsurf_pos.le]
  have hint : IntegrableOn (fun y : Space n => ‖y‖ ^ p) A volume := by
    refine ⟨(by fun_prop : Measurable (fun y : Space n => ‖y‖ ^ p)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ y in A, ‖‖y‖ ^ p‖ₑ) = ∫⁻ y in A, ENNReal.ofReal (‖y‖ ^ p) :=
      lintegral_congr fun y => Real.enorm_eq_ofReal (rpow_nonneg (norm_nonneg _) _)
    rw [hcongr, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y => rpow_nonneg (norm_nonneg _) _)
  rw [hlint] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg hsurf_pos.le hval_nn)).mp hof

/-- Mean-value bound for the reflected Riesz difference kernel `difference l e x y` when `‖y‖ < ‖x‖ / 2`. -/
private lemma difference_le_mvt {l : ℝ} (hl : 0 < l) {e x y : Space n}
    (hyx : ‖y‖ < ‖x‖ / 2) :
    difference l e x y ≤ 2 * l * (‖x‖ / 2) ^ (-l - 1) * ‖y‖ := by
  have hxpos : 0 < ‖x‖ / 2 := (norm_nonneg y).trans_lt hyx
  have hmvt := (convex_ball (0 : Space n) (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun v : Space n => ‖x - v‖ ^ (-l)) (C := l * (‖x‖ / 2) ^ (-l - 1))
    (fun v hv => by
      have hv' : ‖v‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hv
      have hxv : x - v ≠ 0 := norm_pos_iff.mp (by have := norm_sub_norm_le x v; linarith)
      exact ((Scout3.hasFDerivAt_norm_rpow_of_ne (-l) hxv).comp v
        ((hasFDerivAt_const x v).sub (hasFDerivAt_id v))).differentiableAt)
    (fun v hv => by
      have hv' : ‖v‖ < ‖x‖ / 2 := by simpa [mem_ball_zero_iff] using hv
      have hd : ‖x‖ / 2 ≤ ‖x - v‖ := by have := norm_sub_norm_le x v; linarith
      have hxv : x - v ≠ 0 := norm_pos_iff.mp (by linarith)
      have hfd : HasFDerivAt (fun w : Space n => ‖x - w‖ ^ (-l))
          ((fderiv ℝ (fun u : Space n => ‖u‖ ^ (-l)) (x - v)).comp
            (-ContinuousLinearMap.id ℝ (Space n))) v := by
        have h1 : HasFDerivAt (fun w : Space n => x - w) (-ContinuousLinearMap.id ℝ (Space n)) v := by
          have h := (hasFDerivAt_const (𝕜 := ℝ) x v).sub (hasFDerivAt_id (𝕜 := ℝ) v)
          rw [zero_sub] at h; exact h
        exact ((Scout3.hasFDerivAt_norm_rpow_of_ne (-l) hxv).differentiableAt.hasFDerivAt).comp v h1
      rw [hfd.fderiv]
      calc ‖(fderiv ℝ (fun u : Space n => ‖u‖ ^ (-l)) (x - v)).comp
              (-ContinuousLinearMap.id ℝ (Space n))‖
          ≤ ‖fderiv ℝ (fun u : Space n => ‖u‖ ^ (-l)) (x - v)‖ *
              ‖-ContinuousLinearMap.id ℝ (Space n)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (fun u : Space n => ‖u‖ ^ (-l)) (x - v)‖ * 1 := by
            rw [norm_neg]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = l * ‖x - v‖ ^ (-l - 1) := by
            rw [mul_one, Scout3.norm_fderiv_norm_rpow_of_ne (-l) hxv, abs_neg, abs_of_pos hl]
        _ ≤ l * (‖x‖ / 2) ^ (-l - 1) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hxpos hd (by linarith)) hl.le)
    (show σ e y ∈ ball (0 : Space n) (‖x‖ / 2) by
      simpa [mem_ball_zero_iff, (σ e).norm_map] using hyx)
    (show y ∈ ball (0 : Space n) (‖x‖ / 2) by simpa [mem_ball_zero_iff] using hyx)
  have hnorm_sub : ‖y - σ e y‖ ≤ 2 * ‖y‖ := by
    calc ‖y - σ e y‖ ≤ ‖y‖ + ‖σ e y‖ := norm_sub_le y (σ e y)
      _ = 2 * ‖y‖ := by rw [(σ e).norm_map]; ring
  calc difference l e x y ≤ ‖riesz l x y - riesz l x (σ e y)‖ := le_abs_self _
    _ ≤ l * (‖x‖ / 2) ^ (-l - 1) * ‖y - σ e y‖ := hmvt
    _ ≤ l * (‖x‖ / 2) ^ (-l - 1) * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hnorm_sub (by positivity)
    _ = 2 * l * (‖x‖ / 2) ^ (-l - 1) * ‖y‖ := by ring

namespace CenteredSolution

variable {E : Exponents n} (S : CenteredSolution E)

lemma toSolves : E.solves (S.U, S.V) := by
  have := S.neZero
  refine ⟨(volume.ae_ne (0 : Space n)).mono fun x hx => ⟨S.regU.pos x hx, S.regV.pos x hx⟩,
    S.memU, S.memV, ?_, ?_⟩
  · filter_upwards [volume.ae_ne (0 : Space n)] with x hx
    rw [S.rowU x hx]
    unfold Exponents.potential MovingPlanes.X MovingPlanes.source
    congr 1
    refine integral_congr_ae (.of_forall fun y => by ring)
  · filter_upwards [volume.ae_ne (0 : Space n)] with y hy
    rw [S.rowV y hy]
    unfold Exponents.potential MovingPlanes.X MovingPlanes.source
    congr 1
    refine integral_congr_ae (.of_forall fun x => by ring)

/-- For any unweighted centered solution (`E.β = 0, E.γ = 0`), `S.U` and `S.V` are uniformly
bounded on `{0}ᶜ` (derived directly from `unweighted_solutions`). -/
lemma unweighted_bdd (hβ : E.β = 0) (hγ : E.γ = 0) :
    ∃ M > (0 : ℝ), (∀ x : Space n, x ≠ 0 → S.U x ≤ M) ∧ (∀ y : Space n, y ≠ 0 → S.V y ≤ M) := by
  have := S.neZero
  obtain ⟨x₀, U₀, V₀, hUae, hVae, hUc, hVc, _, _, hUtop, hVtop, _⟩ :=
    unweighted_solutions E hβ hγ S.toSolves
  have hbdd_of : ∀ {f f₀ : Space n → ℝ},
      (fun x => f (x + x₀)) =ᵐ[volume] f₀ → Continuous f₀ → MemLp f₀ ∞ volume →
      (∀ x, x ≠ 0 → ContinuousAt f x) → ∃ M > (0 : ℝ), ∀ x, x ≠ 0 → f x ≤ M := by
    intro f f₀ hae hc htop hcf
    have hlt : eLpNormEssSup f₀ volume < ∞ := by
      simpa [eLpNorm_exponent_top] using htop.eLpNorm_lt_top
    let M : ℝ := max (eLpNormEssSup f₀ volume).toReal 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hle_ae : ∀ᵐ z ∂volume, f₀ z ≤ M := by
      filter_upwards [enorm_ae_le_eLpNormEssSup f₀ volume] with z hz
      have h1 : ‖f₀ z‖ ≤ (eLpNormEssSup f₀ volume).toReal := by
        have h := ENNReal.toReal_mono hlt.ne hz
        rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Real.norm_eq_abs] at h
      exact (le_abs_self (f₀ z)).trans (h1.trans (le_max_left _ _))
    have hle_all : ∀ z : Space n, f₀ z ≤ M := fun z => by
      by_contra hgt; push Not at hgt
      have hopen : IsOpen {w : Space n | M < f₀ w} := isOpen_lt continuous_const hc
      have hpos := hopen.measure_pos volume ⟨z, hgt⟩
      have h0 : volume {w : Space n | M < f₀ w} = 0 := by
        rw [show {w : Space n | M < f₀ w} = {w : Space n | ¬ f₀ w ≤ M} by ext w; simp [not_le], ← ae_iff]
        exact hle_ae
      exact hpos.ne' h0
    have hae_sub : f =ᵐ[volume] fun x => f₀ (x - x₀) := by
      have hmp := measurePreserving_sub_right (volume : Measure (Space n)) x₀
      filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
      simpa [sub_add_cancel] using hx
    have heq_on : EqOn f (fun x => f₀ (x - x₀)) ({(0 : Space n)}ᶜ) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae_sub) isOpen_ne
        (fun x hx => (hcf x (by simpa using hx)).continuousWithinAt)
        (hc.comp (continuous_id.sub continuous_const)).continuousOn
    exact ⟨M, hM_pos, fun x hx => (heq_on (by simpa using hx)).le.trans (hle_all (x - x₀))⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := hbdd_of hUae hUc hUtop S.regU.cont
  obtain ⟨M₂, hM₂, hb₂⟩ := hbdd_of hVae hVc hVtop S.regV.cont
  exact ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _),
    fun x hx => (hb₁ x hx).trans (le_max_left _ _),
    fun y hy => (hb₂ y hy).trans (le_max_right _ _)⟩

/-- Logarithmic bound `|score S.U e x| ≤ C * ‖e‖ / ‖x‖` valid for all `x ≠ 0` and all `E`. -/
lemma score_le_div_norm :
    ∃ C > (0 : ℝ), ∀ (e x : Space n), x ≠ 0 → |score S.U e x| ≤ C * ‖e‖ / ‖x‖ := by
  obtain ⟨Lu, hLu, hbu⟩ := S.logBound.1
  have ha_pos : 0 < E.a := by linarith [S.ids.A_pos, E.admissible.left]
  refine ⟨E.a + Lu + 1, by linarith, fun e x hx => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hUx : 0 < S.U x := S.regU.pos x hx
  have hU_eq : ∀ s > 0, S.uRad s = s ^ (-E.a) * S.uLog (Real.log s) := fun s hs => by
    unfold uRad uLog MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    have hexp : Real.exp (E.a * Real.log s) = s ^ E.a := by rw [Real.rpow_def_of_pos hs, mul_comm]
    rw [Real.exp_log hs, hexp, ← mul_assoc, ← rpow_add hs, neg_add_cancel, rpow_zero, one_mul]
  have hhd1 : HasDerivAt (fun s => s ^ (-E.a)) ((-E.a) * ‖x‖ ^ (-E.a - 1)) ‖x‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hxn.ne')
  have hhd2 : HasDerivAt (fun s => S.uLog (Real.log s)) (deriv S.uLog (Real.log ‖x‖) * ‖x‖⁻¹) ‖x‖ :=
    ((S.uLog_contDiff.differentiable one_ne_zero (Real.log ‖x‖)).hasDerivAt).comp ‖x‖
      (Real.hasDerivAt_log hxn.ne')
  have hhd : HasDerivAt S.uRad
      ((-E.a * ‖x‖ ^ (-E.a - 1)) * S.uLog (Real.log ‖x‖) +
        ‖x‖ ^ (-E.a) * (deriv S.uLog (Real.log ‖x‖) * ‖x‖⁻¹)) ‖x‖ := by
    refine (hhd1.mul hhd2).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hxn] with s hs
    exact hU_eq s hs
  have hderiv_bd : |deriv S.uRad ‖x‖| ≤ (E.a + Lu) * S.uRad ‖x‖ / ‖x‖ := by
    rw [hhd.deriv]
    have hterm : (-E.a * ‖x‖ ^ (-E.a - 1)) * S.uLog (Real.log ‖x‖) +
        ‖x‖ ^ (-E.a) * (deriv S.uLog (Real.log ‖x‖) * ‖x‖⁻¹) =
        (-E.a + deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖)) * (S.uRad ‖x‖ / ‖x‖) := by
      rw [hU_eq ‖x‖ hxn, rpow_sub_one hxn.ne']
      field_simp [hxn.ne', (S.uLog_pos (Real.log ‖x‖)).ne']
    rw [hterm, abs_mul, abs_of_pos (div_pos (by rw [← S.uRad_eq hx]; exact hUx) hxn), mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (div_pos (by rw [← S.uRad_eq hx]; exact hUx) hxn).le
    have hlog_le : |deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖)| ≤ Lu := by
      rw [abs_div, abs_of_pos (S.uLog_pos _), div_le_iff₀ (S.uLog_pos _)]
      exact hbu (Real.log ‖x‖)
    calc |-E.a + deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖)|
        ≤ |-E.a| + |deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖)| := abs_add_le _ _
      _ = E.a + |deriv S.uLog (Real.log ‖x‖) / S.uLog (Real.log ‖x‖)| := by
          rw [abs_neg, abs_of_pos ha_pos]
      _ ≤ E.a + Lu := by linarith
  rw [S.score_eq_radial hx]
  unfold translation
  rw [abs_div, abs_of_pos hUx, abs_mul, abs_div, abs_neg, abs_of_pos hxn]
  have hcs : |⟪e, x⟫_ℝ| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
  have hrad_pos : 0 < S.uRad ‖x‖ := by rw [← S.uRad_eq hx]; exact hUx
  calc |deriv S.uRad ‖x‖| / ‖x‖ * |⟪e, x⟫_ℝ| / S.U x
      ≤ ((E.a + Lu) * S.uRad ‖x‖ / ‖x‖) / ‖x‖ * (‖e‖ * ‖x‖) / S.U x := by
        gcongr
    _ = (E.a + Lu) * ‖e‖ / ‖x‖ := by
        rw [← S.uRad_eq hx]; field_simp [hxn.ne', hUx.ne']
    _ ≤ (E.a + Lu + 1) * ‖e‖ / ‖x‖ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)) hxn.le

set_option maxHeartbeats 400000 in
/-- **Global boundedness of unweighted translation scores (`E.β = 0, E.γ = 0`):**
Iterating the polar 5-region bootstrap on `score_identity_left` / `score_identity_right`
from initial decay `‖x‖⁻¹` down to `‖x‖^0` yields uniform global bounds on `{0}ᶜ`
valid for all dimensions `n ≥ 1`, all orders `0 < E.α < n`, and all `P, Q > 0`. -/
lemma score_bdd (hβ : E.β = 0) (hγ : E.γ = 0) :
    ∃ M > (0 : ℝ), ∀ (e x : Space n), x ≠ 0 →
      |score S.U e x| ≤ M * ‖e‖ ∧ |score S.V e x| ≤ M * ‖e‖ := by
  have := S.neZero
  have hα0 : 0 < E.α := E.admissible.order
  obtain ⟨ClogU, hClogU_pos, hClogU⟩ := S.score_le_div_norm
  obtain ⟨ClogV, hClogV_pos, hClogV⟩ := S.swap.score_le_div_norm
  let Clog : ℝ := max ClogU ClogV
  have hClog_pos : 0 < Clog := lt_of_lt_of_le hClogU_pos (le_max_left _ _)
  let e₀ : Space n := S.pole
  have he₀_norm : ‖e₀‖ = 1 := S.pole_norm
  let ρU : ℝ → ℝ := fun r => score S.U e₀ (r • e₀)
  let ρV : ℝ → ℝ := fun r => score S.V e₀ (r • e₀)
  have hscore_by_ρ : ∀ {E' : Exponents n} (S' : CenteredSolution E') (e x : Space n),
      x ≠ 0 → |score S'.U e x| ≤ score S'.U S'.pole (‖x‖ • S'.pole) * ‖e‖ := by
    intro E' S' e x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hre_half : ‖x‖ • S'.pole ∈ half S'.pole := by
      change 0 < ⟪S'.pole, ‖x‖ • S'.pole⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, S'.pole_norm, one_pow, mul_one]
      exact hxn
    have hre_ne : ‖x‖ • S'.pole ≠ 0 := by intro h0; simp [half, h0] at hre_half
    have hre_norm : ‖‖x‖ • S'.pole‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hxn.le, S'.pole_norm, mul_one]
    have hρ_eq : score S'.U S'.pole (‖x‖ • S'.pole) = (-deriv S'.uRad ‖x‖ / S'.U x) := by
      rw [S'.score_eq_radial hre_ne]
      unfold translation
      rw [hre_norm, real_inner_smul_right, real_inner_self_eq_norm_sq, S'.pole_norm, one_pow, mul_one,
        S'.physU.2.1.1 hre_norm]
      field_simp [hxn.ne', (S'.regU.pos x hx).ne']
    have hρ_pos : 0 < score S'.U S'.pole (‖x‖ • S'.pole) := (S'.score_identity_left hre_half).1
    rw [S'.score_eq_radial hx]
    unfold translation
    have hrew : -deriv S'.uRad ‖x‖ / ‖x‖ * ⟪e, x⟫_ℝ / S'.U x =
        score S'.U S'.pole (‖x‖ • S'.pole) * (⟪e, x⟫_ℝ / ‖x‖) := by
      rw [hρ_eq]; ring
    rw [hrew, abs_mul, abs_of_pos hρ_pos, abs_div, abs_of_pos hxn]
    refine mul_le_mul_of_nonneg_left ?_ hρ_pos.le
    rw [div_le_iff₀ hxn]
    exact abs_real_inner_le_norm e x
  -- One-sided polar bootstrap step with fixed step `ε = min (1/2) (E.α / 2) > 0`
  let ε : ℝ := min (1 / 2 : ℝ) (E.α / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hα0)
  have hε_le_α : ε ≤ E.α / 2 := min_le_right _ _
  have h_one_step : ∀ {E' : Exponents n} (S' : CenteredSolution E')
      (hβ' : E'.β = 0) (hγ' : E'.γ = 0) (hα' : E'.α = E.α)
      {θ C : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 < C →
      (∀ r ∈ Ioc (0 : ℝ) 1, score S'.V S'.pole (r • S'.pole) ≤ C * r ^ (-θ)) →
      ∃ C' > (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1,
        score S'.U S'.pole (r • S'.pole) ≤ C' * r ^ (-max (θ - ε) 0) := by
    intro E' S' hβ' hγ' hα' θ C hθ0 hθ1 hC hV_est
    have := S'.neZero
    have hl' : 0 < S'.l := S'.l_pos
    have hα0' : 0 < E'.α := E'.admissible.order
    have hQ0' : 0 < E'.Q := S'.ids.Q_pos
    obtain ⟨M', hM'_pos, _, hV'_bdd⟩ := S'.unweighted_bdd hβ' hγ'
    obtain ⟨Cu', hCu'_pos, hCu'⟩ := S'.score_le_div_norm
    obtain ⟨Cv', hCv'_pos, hCv'⟩ := S'.swap.score_le_div_norm
    have hpole_ne' : S'.pole ≠ 0 := norm_pos_iff.mp (by rw [S'.pole_norm]; exact one_pos)
    have hU'_lo : ∀ x : Space n, x ≠ 0 → ‖x‖ ≤ 1 → S'.U S'.pole ≤ S'.U x := fun x hx hle => by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (S'.physU.2.1.2 x S'.pole hx (by rw [S'.pole_norm]; exact hlt)).le
      · exact (S'.physU.2.1.1 (by rw [S'.pole_norm]; exact heq)).ge
    have hUpole_pos : 0 < S'.U S'.pole := S'.regU.pos S'.pole hpole_ne'
    have hsurf_pos : 0 < (SecantSpectrum.surface n).real univ :=
      SecantSpectrum.surface_pos (NeZero.pos n)
    have hrow_pole_int : Integrable (fun y : Space n => riesz S'.l S'.pole y * S'.V y ^ E'.Q) volume := by
      have hrow : S'.U S'.pole = ‖S'.pole‖ ^ (-E'.β) * MovingPlanes.X S'.l E'.γ E'.Q S'.V S'.pole :=
        S'.rowU S'.pole hpole_ne'
      have hXp : 0 < MovingPlanes.X S'.l E'.γ E'.Q S'.V S'.pole := by
        rw [hβ', neg_zero, rpow_zero, one_mul] at hrow
        exact hrow ▸ hUpole_pos
      have hint : Integrable (fun y => riesz S'.l S'.pole y * MovingPlanes.source E'.γ E'.Q S'.V y) volume := by
        by_contra hni; exact hXp.ne' (integral_undef hni)
      refine hint.congr (.of_forall fun y => ?_)
      dsimp only; unfold MovingPlanes.source; rw [hγ', neg_zero, rpow_zero, one_mul]
    have hrow_pole_eq : (∫ y : Space n, riesz S'.l S'.pole y * S'.V y ^ E'.Q) = S'.U S'.pole := by
      have hrow : S'.U S'.pole = ‖S'.pole‖ ^ (-E'.β) * MovingPlanes.X S'.l E'.γ E'.Q S'.V S'.pole :=
        S'.rowU S'.pole hpole_ne'
      rw [hβ', neg_zero, rpow_zero, one_mul] at hrow
      rw [hrow]; unfold MovingPlanes.X MovingPlanes.source
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only; rw [hγ', neg_zero, rpow_zero, one_mul]
    let θ' : ℝ := max (θ - ε) 0
    have hθ'_nn : 0 ≤ θ' := le_max_right _ _
    have hθ'_le_α : -θ' ≤ E'.α - θ := by
      have h1 : θ - ε ≤ θ' := le_max_left _ _
      linarith [hε_le_α, hα']
    let q : ℝ := min (E'.α - 2 - θ) (-3 / 2 : ℝ)
    have hq_le_exp : q ≤ E'.α - 2 - θ := min_le_left _ _
    have hq_le_m32 : q ≤ -3 / 2 := min_le_right _ _
    have hq1_neg : q + 1 ≤ -1 / 2 := by linarith
    have hq2_ge : -θ' ≤ q + 2 := by
      rcases le_total (E'.α - 2 - θ) (-3 / 2 : ℝ) with hle | hle
      · rw [show q = E'.α - 2 - θ from min_eq_left hle]; linarith
      · rw [show q = -3 / 2 from min_eq_right hle]; linarith
    have hscoreV'_le : ∀ y : Space n, y ≠ 0 → ‖y‖ ≤ 1 → |score S'.V S'.pole y| ≤ C * ‖y‖ ^ (-θ) := fun y hy hy1 => by
      have h1 : |score S'.V S'.pole y| ≤ score S'.V S'.pole (‖y‖ • S'.pole) * ‖S'.pole‖ :=
        hscore_by_ρ S'.swap S'.pole y hy
      rw [S'.pole_norm, mul_one] at h1
      exact h1.trans (hV_est ‖y‖ ⟨norm_pos_iff.mpr hy, hy1⟩)
    let ω := (SecantSpectrum.surface n).real univ
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 - θ := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
      linarith
    let C₁ : ℝ := 2 * S'.l * 2 ^ (S'.l + 1) * M' ^ E'.Q * C * ω * (1 / ((n : ℝ) + 1 - θ))
    let C₂ : ℝ := 2 ^ θ * M' ^ E'.Q * C * ω * (4 ^ E'.α / E'.α)
    let C₃ : ℝ := 2 * S'.l * 2 ^ (S'.l + 1) * M' ^ E'.Q * C * ω * 2
    let C₄ : ℝ := 2 ^ S'.l * M' ^ E'.Q * Cv' * (volume : Measure (Space n)).real (ball (0 : Space n) 2)
    let C₅ : ℝ := 4 ^ S'.l * Cv' * S'.U S'.pole
    let C_tot : ℝ := max (2 * Cu') (E'.Q / S'.U S'.pole * (C₁ + C₂ + C₃ + C₄ + C₅)) + 1
    have hC_tot_pos : 0 < C_tot := by
      have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
      have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
      have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
      have hC₄ : 0 ≤ C₄ := by unfold C₄; positivity
      have hC₅ : 0 ≤ C₅ := by unfold C₅; positivity
      unfold C_tot; positivity
    refine ⟨C_tot, hC_tot_pos, fun r hr => ?_⟩
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have h1_le_rθ' : 1 ≤ r ^ (-θ') := by
      have := rpow_le_rpow_of_nonpos hr0 hr1 (neg_nonpos.mpr hθ'_nn)
      rwa [one_rpow] at this
    have hx_half : r • S'.pole ∈ half S'.pole := by
      change 0 < ⟪S'.pole, r • S'.pole⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, S'.pole_norm, one_pow, mul_one]
      exact hr0
    have hx_ne : r • S'.pole ≠ 0 := by intro h0; simp [half, h0] at hx_half
    have hx_norm : ‖r • S'.pole‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, S'.pole_norm, mul_one]
    by_cases hr_half : 1 / 2 < r
    · have hbd := hCu' S'.pole (r • S'.pole) hx_ne
      rw [hx_norm, S'.pole_norm, mul_one] at hbd
      have hsc_pos : 0 < score S'.U S'.pole (r • S'.pole) := (S'.score_identity_left hx_half).1
      calc score S'.U S'.pole (r • S'.pole)
          ≤ |score S'.U S'.pole (r • S'.pole)| := le_abs_self _
        _ ≤ Cu' / r := hbd
        _ ≤ Cu' / (1 / 2) := div_le_div_of_nonneg_left hCu'_pos.le (by norm_num) hr_half.le
        _ = 2 * Cu' := by ring
        _ ≤ C_tot := by unfold C_tot; linarith [le_max_left (2 * Cu') (E'.Q / S'.U S'.pole * (C₁ + C₂ + C₃ + C₄ + C₅))]
        _ ≤ C_tot * r ^ (-θ') := le_mul_of_one_le_right hC_tot_pos.le h1_le_rθ'
    · push Not at hr_half
      let x : Space n := r • S'.pole
      have hx_eq_r : ‖x‖ = r := hx_norm
      have hsc_id := S'.score_identity_left hx_half
      have hsc_eq : score S'.U S'.pole x =
          E'.Q * applyK (S'.probV.restrict (half S'.pole))
            (conditional S'.l E'.β E'.γ S'.mass S'.U S'.V S'.pole) (score S'.V S'.pole) x := by
        have h := hsc_id.2.2.2.2.2
        have h1 : E'.β * bVec S'.pole x = 0 := by rw [hβ', zero_mul]
        have h2 : E'.γ * applyK (S'.probV.restrict (half S'.pole))
            (conditional S'.l E'.β E'.γ S'.mass S'.U S'.V S'.pole) (bVec S'.pole) x = 0 := by rw [hγ', zero_mul]
        linarith
      -- Convert `applyK` on `S'.probV.restrict (half S'.pole)` to a `volume` integral
      let g : Space n → ℝ := fun y =>
        difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y
      have hd_meas : Measurable (fun y : Space n => (ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1)) :=
        measurable_const.mul (S'.regV.meas.enorm.pow_const _)
      have hd_lt : ∀ᵐ y ∂volume.restrict (half S'.pole),
          (ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1) < ∞ :=
        .of_forall fun _ => ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr S'.mass_pos))
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) enorm_ne_top)
      have hprobV_r : S'.probV.restrict (half S'.pole) =
          (volume.restrict (half S'.pole)).withDensity
            (fun y => (ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1)) := by
        rw [S'.probV_eq_withDensity, restrict_withDensity (half_measurable S'.pole)]
      have hpt : ∀ y ∈ half S'.pole,
          ((ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1)).toReal •
            (conditional S'.l E'.β E'.γ S'.mass S'.U S'.V S'.pole x y * score S'.V S'.pole y) =
          (S'.U x)⁻¹ * g y := fun y hy => by
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        have hVy : 0 < S'.V y := S'.regV.pos y hy0
        have hUx : 0 < S'.U x := S'.regU.pos x hx_ne
        have hden : ((ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1)).toReal =
            S'.mass⁻¹ * S'.V y ^ (E'.Q + 1) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal S'.mass_pos.le,
            ← ENNReal.toReal_rpow, Real.enorm_eq_ofReal hVy.le, ENNReal.toReal_ofReal hVy.le]
        rw [smul_eq_mul, hden]
        unfold conditional g
        rw [hβ', hγ', rpow_zero, rpow_zero, mul_one, mul_one, rpow_add_one hVy.ne']
        field_simp [S'.mass_pos.ne', hUx.ne', hVy.ne']
      have hg_int : IntegrableOn g (half S'.pole) volume := by
        have h1 := hsc_id.2.2.2.1
        rw [hprobV_r, integrable_withDensity_iff_integrable_smul₀' hd_meas.aemeasurable hd_lt] at h1
        refine (h1.const_mul (S'.U x)).congr ?_
        filter_upwards [ae_restrict_mem (half_measurable S'.pole)] with y hy
        rw [hpt y hy, ← mul_assoc, mul_inv_cancel₀ (S'.regU.pos x hx_ne).ne', one_mul]
      have hg_eq : score S'.U S'.pole x = (E'.Q / S'.U x) * ∫ y in half S'.pole, g y := by
        rw [hsc_eq]
        dsimp only [applyK]
        rw [hprobV_r, integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt]
        have hcongr : (∫ y in half S'.pole,
            ((ENNReal.ofReal S'.mass)⁻¹ * ‖S'.V y‖ₑ ^ (E'.Q + 1)).toReal •
              (conditional S'.l E'.β E'.γ S'.mass S'.U S'.V S'.pole x y * score S'.V S'.pole y)) =
            (S'.U x)⁻¹ * ∫ y in half S'.pole, g y := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun (half_measurable S'.pole) hpt
        rw [hcongr]; ring
      -- 5-region integrable dominating sum `b₁ + b₂ + b₃ + b₄ + b₅` on `Space n`
      let b₁ : Space n → ℝ := (ball (0 : Space n) (r / 2)).indicator
        (fun y => (2 * S'.l * (r / 2) ^ (-S'.l - 1) * M' ^ E'.Q * C) * ‖y‖ ^ (1 - θ))
      let b₂ : Space n → ℝ := (ball x (4 * r)).indicator
        (fun y => ((r / 2) ^ (-θ) * M' ^ E'.Q * C) * ‖x - y‖ ^ (-S'.l))
      let A₃ : Set (Space n) := {y : Space n | 2 * r < ‖y‖ ∧ ‖y‖ ≤ 1}
      let b₃ : Space n → ℝ := A₃.indicator
        (fun y => (2 * S'.l * 2 ^ (S'.l + 1) * r * M' ^ E'.Q * C) * ‖y‖ ^ (q + 1 - (n : ℝ)))
      let b₄ : Space n → ℝ := (ball (0 : Space n) 2).indicator
        (fun _ => 2 ^ S'.l * M' ^ E'.Q * Cv')
      let b₅ : Space n → ℝ := fun y => 4 ^ S'.l * Cv' * (riesz S'.l S'.pole y * S'.V y ^ E'.Q)
      -- Integrability and exact integral bounds for each `bᵢ`
      have hb₁_pair := integral_ball_rpow (n := n) (p := 1 - θ) (R := r / 2) (by linarith) (half_pos hr0)
      have hb₁_int : Integrable b₁ volume :=
        IntegrableOn.integrable_indicator (hb₁_pair.1.const_mul _) measurableSet_ball
      have hb₁_le : (∫ y, b₁ y) ≤ C₁ * r ^ (-θ') := by
        rw [integral_indicator measurableSet_ball, integral_const_mul, hb₁_pair.2]
        have h1 : (r / 2) ^ (-S'.l - 1) * (r / 2) ^ (1 - θ + (n : ℝ)) = (r / 2) ^ (E'.α - θ) := by
          rw [← rpow_add (half_pos hr0)]
          congr 1; unfold l; ring
        have h2 : (r / 2) ^ (E'.α - θ) = 2 ^ (θ - E'.α) * r ^ (E'.α - θ) := by
          rw [div_rpow hr0.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num),
            show -(E'.α - θ) = θ - E'.α by ring, mul_comm]
        have h3 : (2 : ℝ) ^ (θ - E'.α) ≤ (2 : ℝ) ^ (S'.l + 1) := by
          refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
          linarith [hl', hθ1, hα0']
        have h4 : r ^ (E'.α - θ) ≤ r ^ (-θ') := rpow_le_rpow_of_exponent_ge hr0 hr1 hθ'_le_α
        calc (2 * S'.l * (r / 2) ^ (-S'.l - 1) * M' ^ E'.Q * C) *
              (ω * ((r / 2) ^ (1 - θ + (n : ℝ)) / (1 - θ + (n : ℝ))))
            = (2 * S'.l * M' ^ E'.Q * C * ω * (1 / ((n : ℝ) + 1 - θ))) *
                ((r / 2) ^ (-S'.l - 1) * (r / 2) ^ (1 - θ + (n : ℝ))) := by
              rw [show 1 - θ + (n : ℝ) = (n : ℝ) + 1 - θ by ring]; ring
          _ = (2 * S'.l * M' ^ E'.Q * C * ω * (1 / ((n : ℝ) + 1 - θ))) *
                (2 ^ (θ - E'.α) * r ^ (E'.α - θ)) := by rw [h1, h2]
          _ ≤ (2 * S'.l * M' ^ E'.Q * C * ω * (1 / ((n : ℝ) + 1 - θ))) *
                (2 ^ (S'.l + 1) * r ^ (-θ')) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul h3 h4 (rpow_nonneg hr0.le _) (by positivity)
          _ = C₁ * r ^ (-θ') := by unfold C₁; ring
      have hb₂_pair := integral_ball_rpow (n := n) (p := -S'.l) (R := 4 * r)
        (by unfold l; linarith) (by positivity)
      have hb₂_shift : IntegrableOn (fun y : Space n => ‖x - y‖ ^ (-S'.l)) (ball x (4 * r)) volume ∧
          (∫ y in ball x (4 * r), ‖x - y‖ ^ (-S'.l)) = ω * ((4 * r) ^ E'.α / E'.α) := by
        have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space n)) x
        have hemb := (Homeomorph.subLeft x).measurableEmbedding
        have hpre : (fun z => x - z) ⁻¹' ball x (4 * r) = ball (0 : Space n) (4 * r) := by
          ext z; simp [Metric.mem_ball, dist_eq_norm]
        have h1 : Integrable ((ball x (4 * r)).indicator (fun y => ‖x - y‖ ^ (-S'.l))) volume := by
          have h0 : Integrable ((ball (0 : Space n) (4 * r)).indicator (fun z => ‖z‖ ^ (-S'.l))) volume :=
            IntegrableOn.integrable_indicator hb₂_pair.1 measurableSet_ball
          rw [← hmp.integrable_comp_emb hemb]
          refine h0.congr (.of_forall fun z => ?_)
          by_cases hz : z ∈ ball (0 : Space n) (4 * r)
          · have hxz : x - z ∈ ball x (4 * r) := by rw [← hpre] at hz; exact hz
            simp [indicator_of_mem hz, indicator_of_mem hxz]
          · have hxz : x - z ∉ ball x (4 * r) := by rw [← hpre] at hz; exact hz
            simp [indicator_of_notMem hz, indicator_of_notMem hxz]
        refine ⟨(integrable_indicator_iff measurableSet_ball).mp h1, ?_⟩
        rw [← integral_indicator measurableSet_ball, ← hmp.integral_comp hemb]
        have heq : (∫ z, (ball x (4 * r)).indicator (fun y => ‖x - y‖ ^ (-S'.l)) (x - z)) =
            ∫ z in ball (0 : Space n) (4 * r), ‖z‖ ^ (-S'.l) := by
          rw [← integral_indicator measurableSet_ball]
          refine integral_congr_ae (.of_forall fun z => ?_)
          by_cases hz : z ∈ ball (0 : Space n) (4 * r)
          · have hxz : x - z ∈ ball x (4 * r) := by rw [← hpre] at hz; exact hz
            simp [indicator_of_mem hz, indicator_of_mem hxz]
          · have hxz : x - z ∉ ball x (4 * r) := by rw [← hpre] at hz; exact hz
            simp [indicator_of_notMem hz, indicator_of_notMem hxz]
        rw [heq, hb₂_pair.2, show -S'.l + (n : ℝ) = E'.α by unfold l; ring]
      have hb₂_int : Integrable b₂ volume :=
        IntegrableOn.integrable_indicator (hb₂_shift.1.const_mul _) measurableSet_ball
      have hb₂_le : (∫ y, b₂ y) ≤ C₂ * r ^ (-θ') := by
        rw [integral_indicator measurableSet_ball, integral_const_mul, hb₂_shift.2]
        have h1 : (r / 2) ^ (-θ) = 2 ^ θ * r ^ (-θ) := by
          rw [div_rpow hr0.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num), neg_neg, mul_comm]
        have h2 : (4 * r) ^ E'.α = 4 ^ E'.α * r ^ E'.α := mul_rpow (by norm_num) hr0.le
        have h3 : r ^ (-θ) * r ^ E'.α = r ^ (E'.α - θ) := by
          rw [← rpow_add hr0]; congr 1; ring
        have h4 : r ^ (E'.α - θ) ≤ r ^ (-θ') := rpow_le_rpow_of_exponent_ge hr0 hr1 hθ'_le_α
        calc ((r / 2) ^ (-θ) * M' ^ E'.Q * C) * (ω * ((4 * r) ^ E'.α / E'.α))
            = C₂ * (r ^ (-θ) * r ^ E'.α) := by rw [h1, h2]; unfold C₂; ring
          _ = C₂ * r ^ (E'.α - θ) := by rw [h3]
          _ ≤ C₂ * r ^ (-θ') := mul_le_mul_of_nonneg_left h4 (by unfold C₂; positivity)
      have hA₃_meas : MeasurableSet A₃ :=
        (isOpen_lt continuous_const continuous_norm).measurableSet.inter
          (isClosed_le continuous_norm continuous_const).measurableSet
      have hb₃_pair := integral_annulus_rpow (n := n) (p := q + 1 - (n : ℝ)) (R₁ := 2 * r) (R₂ := 1)
        (by positivity) (by linarith) (by linarith)
      have hb₃_int : Integrable b₃ volume :=
        IntegrableOn.integrable_indicator (hb₃_pair.1.const_mul _) hA₃_meas
      have hb₃_le : (∫ y, b₃ y) ≤ C₃ * r ^ (-θ') := by
        rw [integral_indicator hA₃_meas, integral_const_mul, hb₃_pair.2,
          show q + 1 - (n : ℝ) + (n : ℝ) = q + 1 by ring, one_rpow]
        have hdiv : (1 - (2 * r) ^ (q + 1)) / (q + 1) ≤ 2 * r ^ (q + 1) := by
          have hneg : 0 < -(q + 1) := by linarith
          have hrew : (1 - (2 * r) ^ (q + 1)) / (q + 1) = ((2 * r) ^ (q + 1) - 1) / (-(q + 1)) := by
            field_simp [hneg.ne', (by linarith : q + 1 ≠ 0)]; ring
          rw [hrew]
          have h2q : (2 : ℝ) ^ (q + 1) ≤ 1 := by
            have := rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2) (by linarith : q + 1 ≤ 0)
            rwa [one_rpow] at this
          calc ((2 * r) ^ (q + 1) - 1) / (-(q + 1))
              ≤ (2 * r) ^ (q + 1) / (-(q + 1)) := div_le_div_of_nonneg_right (by linarith) hneg.le
            _ ≤ (2 * r) ^ (q + 1) / (1 / 2) :=
                div_le_div_of_nonneg_left (rpow_nonneg (by positivity) _) (by norm_num) (by linarith)
            _ = 2 * (2 ^ (q + 1) * r ^ (q + 1)) := by rw [mul_rpow (by norm_num) hr0.le]; ring
            _ ≤ 2 * (1 * r ^ (q + 1)) := by gcongr
            _ = 2 * r ^ (q + 1) := by ring
        have hrq : r * r ^ (q + 1) ≤ r ^ (-θ') := by
          have h1 : r * r ^ (q + 1) = r ^ (q + 2) := by
            nth_rw 1 [← rpow_one r]
            rw [← rpow_add hr0]; congr 1; ring
          rw [h1]
          exact rpow_le_rpow_of_exponent_ge hr0 hr1 hq2_ge
        calc (2 * S'.l * 2 ^ (S'.l + 1) * r * M' ^ E'.Q * C) * (ω * ((1 - (2 * r) ^ (q + 1)) / (q + 1)))
            ≤ (2 * S'.l * 2 ^ (S'.l + 1) * r * M' ^ E'.Q * C) * (ω * (2 * r ^ (q + 1))) := by gcongr
          _ = C₃ * (r * r ^ (q + 1)) := by unfold C₃; ring
          _ ≤ C₃ * r ^ (-θ') := mul_le_mul_of_nonneg_left hrq (by unfold C₃; positivity)
      have hb₄_int : Integrable b₄ volume :=
        IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
      have hb₄_le : (∫ y, b₄ y) ≤ C₄ * r ^ (-θ') := by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
        exact le_mul_of_one_le_right (by positivity) h1_le_rθ'
      have hb₅_int : Integrable b₅ volume := hrow_pole_int.const_mul _
      have hb₅_le : (∫ y, b₅ y) ≤ C₅ * r ^ (-θ') := by
        dsimp only [b₅]
        rw [integral_const_mul, hrow_pole_eq]
        exact le_mul_of_one_le_right (by positivity) h1_le_rθ'
      -- Pointwise domination `g y ≤ b₁ y + b₂ y + b₃ y + b₄ y + b₅ y` a.e. on `half S'.pole`!
      have hb_nn : ∀ y : Space n, y ≠ 0 → 0 ≤ b₁ y ∧ 0 ≤ b₂ y ∧ 0 ≤ b₃ y ∧ 0 ≤ b₄ y ∧ 0 ≤ b₅ y := fun y hy0 =>
        ⟨indicator_nonneg (fun _ _ => by positivity) _,
         indicator_nonneg (fun _ _ => by positivity) _,
         indicator_nonneg (fun _ _ => by positivity) _,
         indicator_nonneg (fun _ _ => by positivity) _,
         mul_nonneg (by positivity) (mul_nonneg (rpow_nonneg (norm_nonneg _) _)
           (rpow_nonneg (S'.regV.pos y hy0).le _))⟩
      have hdom : ∀ᵐ y ∂volume.restrict (half S'.pole),
          g y ≤ b₁ y + b₂ y + b₃ y + b₄ y + b₅ y := by
        filter_upwards [ae_restrict_mem (half_measurable S'.pole),
          ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hVpos : 0 < S'.V y := S'.regV.pos y hy0
        have hVle : S'.V y ^ E'.Q ≤ M' ^ E'.Q := rpow_le_rpow hVpos.le (hV'_bdd y hy0) hQ0'.le
        have hdiff_pos : 0 < difference S'.l S'.pole x y := kernel_pos hl' hx_half hy (Ne.symm hyx)
        have hscV_pos : 0 < score S'.V S'.pole y := (S'.score_identity_right hy).1
        have hdiff_le_riesz : difference S'.l S'.pole x y ≤ ‖x - y‖ ^ (-S'.l) :=
          sub_le_self _ (rpow_nonneg (norm_nonneg _) _)
        obtain ⟨h1n, h2n, h3n, h4n, h5n⟩ := hb_nn y hy0
        dsimp only [g]
        by_cases hR1 : ‖y‖ < r / 2
        · have hmem : y ∈ ball (0 : Space n) (r / 2) := by simpa [mem_ball_zero_iff] using hR1
          have hdm : difference S'.l S'.pole x y ≤ 2 * S'.l * (r / 2) ^ (-S'.l - 1) * ‖y‖ :=
            hx_eq_r ▸ difference_le_mvt hl' (hx_eq_r.symm ▸ hR1)
          have hsc_le : score S'.V S'.pole y ≤ C * ‖y‖ ^ (-θ) :=
            (le_abs_self _).trans (hscoreV'_le y hy0 (by linarith))
          have hle1 : difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y ≤ b₁ y := by
            dsimp only [b₁]; rw [indicator_of_mem hmem]
            have hpow : ‖y‖ * ‖y‖ ^ (-θ) = ‖y‖ ^ (1 - θ) := by
              nth_rw 1 [← rpow_one ‖y‖]
              rw [← rpow_add hyn, sub_eq_add_neg]
            calc difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y
                ≤ (2 * S'.l * (r / 2) ^ (-S'.l - 1) * ‖y‖) * M' ^ E'.Q * (C * ‖y‖ ^ (-θ)) := by
                  gcongr
              _ = (2 * S'.l * (r / 2) ^ (-S'.l - 1) * M' ^ E'.Q * C) * (‖y‖ * ‖y‖ ^ (-θ)) := by ring
              _ = (2 * S'.l * (r / 2) ^ (-S'.l - 1) * M' ^ E'.Q * C) * ‖y‖ ^ (1 - θ) := by rw [hpow]
          linarith
        · push Not at hR1
          by_cases hR2 : ‖y‖ ≤ 2 * r
          · have hmem : y ∈ ball x (4 * r) := by
              rw [Metric.mem_ball, dist_eq_norm]
              have := norm_sub_le y x
              linarith [hx_eq_r, hr0, hR2]
            have hsc_le : score S'.V S'.pole y ≤ C * (r / 2) ^ (-θ) :=
              ((le_abs_self _).trans (hscoreV'_le y hy0 (by linarith))).trans
                (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (half_pos hr0) hR1 (neg_nonpos.mpr hθ0)) hC.le)
            have hle2 : difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y ≤ b₂ y := by
              dsimp only [b₂]; rw [indicator_of_mem hmem]
              calc difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y
                  ≤ ‖x - y‖ ^ (-S'.l) * M' ^ E'.Q * (C * (r / 2) ^ (-θ)) := by gcongr
                _ = ((r / 2) ^ (-θ) * M' ^ E'.Q * C) * ‖x - y‖ ^ (-S'.l) := by ring
            linarith
          · push Not at hR2
            by_cases hR3 : ‖y‖ ≤ 1
            · have hmem : y ∈ A₃ := ⟨hR2, hR3⟩
              have hdm : difference S'.l S'.pole x y ≤ 2 * S'.l * 2 ^ (S'.l + 1) * r * ‖y‖ ^ (-S'.l - 1) := by
                rw [← difference_symm]
                have h1 := difference_le_mvt hl' (e := S'.pole) (x := y) (y := x) (by linarith [hx_eq_r, hR2])
                rw [hx_eq_r, div_rpow hyn.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num),
                  show -(-S'.l - 1) = S'.l + 1 by ring] at h1
                linarith
              have hsc_le : score S'.V S'.pole y ≤ C * ‖y‖ ^ (-θ) :=
                (le_abs_self _).trans (hscoreV'_le y hy0 hR3)
              have hle3 : difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y ≤ b₃ y := by
                dsimp only [b₃]; rw [indicator_of_mem hmem]
                have hpow : ‖y‖ ^ (-S'.l - 1) * ‖y‖ ^ (-θ) ≤ ‖y‖ ^ (q + 1 - (n : ℝ)) := by
                  rw [← rpow_add hyn]
                  refine rpow_le_rpow_of_exponent_ge hyn hR3 ?_
                  unfold l; linarith
                calc difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y
                    ≤ (2 * S'.l * 2 ^ (S'.l + 1) * r * ‖y‖ ^ (-S'.l - 1)) * M' ^ E'.Q * (C * ‖y‖ ^ (-θ)) := by
                      gcongr
                  _ = (2 * S'.l * 2 ^ (S'.l + 1) * r * M' ^ E'.Q * C) * (‖y‖ ^ (-S'.l - 1) * ‖y‖ ^ (-θ)) := by ring
                  _ ≤ (2 * S'.l * 2 ^ (S'.l + 1) * r * M' ^ E'.Q * C) * ‖y‖ ^ (q + 1 - (n : ℝ)) := by
                      gcongr
              linarith
            · push Not at hR3
              have hsc_far : score S'.V S'.pole y ≤ Cv' := by
                have h : |score S'.V S'.pole y| ≤ Cv' * ‖S'.pole‖ / ‖y‖ := hCv' S'.pole y hy0
                rw [S'.pole_norm, mul_one] at h
                exact ((le_abs_self _).trans h).trans (div_le_self hCv'_pos.le hR3.le)
              by_cases hR4 : ‖y‖ < 2
              · have hmem : y ∈ ball (0 : Space n) 2 := by simpa [mem_ball_zero_iff] using hR4
                have hxy_ge : (1 / 2 : ℝ) ≤ ‖x - y‖ := by
                  have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith [hx_eq_r, hr_half, hR3]
                have hker_le : difference S'.l S'.pole x y ≤ 2 ^ S'.l := by
                  calc difference S'.l S'.pole x y ≤ ‖x - y‖ ^ (-S'.l) := hdiff_le_riesz
                    _ ≤ (1 / 2 : ℝ) ^ (-S'.l) := rpow_le_rpow_of_nonpos (by norm_num) hxy_ge (neg_nonpos.mpr hl'.le)
                    _ = 2 ^ S'.l := by rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg]
                have hle4 : difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y ≤ b₄ y := by
                  dsimp only [b₄]; rw [indicator_of_mem hmem]
                  gcongr
                linarith
              · push Not at hR4
                have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
                  have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith [hx_eq_r, hr_half, hR4]
                have hpy_le : ‖S'.pole - y‖ ≤ 2 * ‖y‖ := by
                  have := norm_sub_le S'.pole y; rw [S'.pole_norm] at this; linarith
                have hpy_pos : 0 < ‖S'.pole - y‖ := norm_pos_iff.mpr (by
                  intro h0; have := sub_eq_zero.mp h0; subst this; rw [S'.pole_norm] at hR4; linarith)
                have hker_le : difference S'.l S'.pole x y ≤ 4 ^ S'.l * riesz S'.l S'.pole y := by
                  unfold riesz
                  have h1 : ‖S'.pole - y‖ / 4 ≤ ‖x - y‖ := by linarith
                  calc difference S'.l S'.pole x y ≤ ‖x - y‖ ^ (-S'.l) := hdiff_le_riesz
                    _ ≤ (‖S'.pole - y‖ / 4) ^ (-S'.l) :=
                        rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hl'.le)
                    _ = 4 ^ S'.l * ‖S'.pole - y‖ ^ (-S'.l) := by
                        rw [div_rpow hpy_pos.le (by norm_num), div_eq_mul_inv, ← rpow_neg (by norm_num),
                          neg_neg, mul_comm]
                have hle5 : difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y ≤ b₅ y := by
                  dsimp only [b₅]
                  have hriesz_nn : 0 ≤ riesz S'.l S'.pole y := rpow_nonneg (norm_nonneg _) _
                  calc difference S'.l S'.pole x y * S'.V y ^ E'.Q * score S'.V S'.pole y
                      ≤ (4 ^ S'.l * riesz S'.l S'.pole y) * S'.V y ^ E'.Q * Cv' := by gcongr
                    _ = 4 ^ S'.l * Cv' * (riesz S'.l S'.pole y * S'.V y ^ E'.Q) := by ring
                linarith
      -- Integrate the domination inequality!
      let bsum : Space n → ℝ := fun y => (((b₁ y + b₂ y) + b₃ y) + b₄ y) + b₅ y
      have hb12_int : Integrable (fun y => b₁ y + b₂ y) volume := hb₁_int.add hb₂_int
      have hb123_int : Integrable (fun y => (b₁ y + b₂ y) + b₃ y) volume := hb12_int.add hb₃_int
      have hb1234_int : Integrable (fun y => ((b₁ y + b₂ y) + b₃ y) + b₄ y) volume := hb123_int.add hb₄_int
      have hbsum_int : Integrable bsum volume := hb1234_int.add hb₅_int
      have hbsum_nn : ∀ᵐ y ∂volume, 0 ≤ bsum y :=
        (volume.ae_ne (0 : Space n)).mono fun y hy0 => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hb_nn y hy0; dsimp only [bsum]; linarith
      have hint_le : (∫ y in half S'.pole, g y) ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * r ^ (-θ') := by
        have hsum_eq : (∫ y, bsum y) =
            ((((∫ y, b₁ y) + ∫ y, b₂ y) + ∫ y, b₃ y) + ∫ y, b₄ y) + ∫ y, b₅ y := by
          dsimp only [bsum]
          rw [integral_add hb1234_int hb₅_int, integral_add hb123_int hb₄_int,
            integral_add hb12_int hb₃_int, integral_add hb₁_int hb₂_int]
        calc (∫ y in half S'.pole, g y)
            ≤ ∫ y in half S'.pole, bsum y := integral_mono_ae hg_int hbsum_int.integrableOn hdom
          _ ≤ ∫ y, bsum y := setIntegral_le_integral hbsum_int hbsum_nn
          _ = ((((∫ y, b₁ y) + ∫ y, b₂ y) + ∫ y, b₃ y) + ∫ y, b₄ y) + ∫ y, b₅ y := hsum_eq
          _ ≤ (((C₁ * r ^ (-θ') + C₂ * r ^ (-θ')) + C₃ * r ^ (-θ')) + C₄ * r ^ (-θ')) + C₅ * r ^ (-θ') :=
              add_le_add (add_le_add (add_le_add (add_le_add hb₁_le hb₂_le) hb₃_le) hb₄_le) hb₅_le
          _ = (C₁ + C₂ + C₃ + C₄ + C₅) * r ^ (-θ') := by ring
      have hU_ge : S'.U S'.pole ≤ S'.U x := hU'_lo x hx_ne (by linarith)
      have hcoeff : E'.Q / S'.U x ≤ E'.Q / S'.U S'.pole :=
        div_le_div_of_nonneg_left hQ0'.le hUpole_pos hU_ge
      have hg_int_nn : 0 ≤ ∫ y in half S'.pole, g y := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable S'.pole),
          ae_restrict_of_ae (volume.ae_ne x)] with y hy hyx
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        exact mul_nonneg (mul_nonneg (kernel_pos hl' hx_half hy (Ne.symm hyx)).le
          (rpow_nonneg (S'.regV.pos y hy0).le _)) (S'.score_identity_right hy).1.le
      rw [hg_eq]
      calc (E'.Q / S'.U x) * ∫ y in half S'.pole, g y
          ≤ (E'.Q / S'.U S'.pole) * ((C₁ + C₂ + C₃ + C₄ + C₅) * r ^ (-θ')) :=
            mul_le_mul hcoeff hint_le hg_int_nn (by positivity)
        _ = (E'.Q / S'.U S'.pole * (C₁ + C₂ + C₃ + C₄ + C₅)) * r ^ (-θ') := by ring
        _ ≤ C_tot * r ^ (-θ') := by
            refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hr0.le _)
            unfold C_tot; linarith [le_max_right (2 * Cu') (E'.Q / S'.U S'.pole * (C₁ + C₂ + C₃ + C₄ + C₅))]
  -- Induct `k` steps from `θ₀ = 1` down to `max (1 - k * ε) 0`!
  have h_iter : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1,
      ρU r ≤ C * r ^ (-max (1 - (k : ℝ) * ε) 0) ∧ ρV r ≤ C * r ^ (-max (1 - (k : ℝ) * ε) 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Clog, hClog_pos, fun r hr => ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_left zero_le_one]
      have hr0 : 0 < r := hr.1
      have hre_ne : r • e₀ ≠ 0 := norm_pos_iff.mp (by rw [norm_smul, Real.norm_of_nonneg hr0.le, he₀_norm, mul_one]; exact hr0)
      have hre_norm : ‖r • e₀‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, he₀_norm, mul_one]
      constructor
      · have h := hClogU e₀ (r • e₀) hre_ne
        rw [he₀_norm, hre_norm, mul_one, div_eq_mul_inv, ← rpow_neg_one] at h
        exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hr0.le _)))
      · have h : |score S.V e₀ (r • e₀)| ≤ ClogV * ‖e₀‖ / ‖r • e₀‖ := hClogV e₀ (r • e₀) hre_ne
        rw [he₀_norm, hre_norm, mul_one, div_eq_mul_inv, ← rpow_neg_one] at h
        exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr0.le _)))
    | succ k ih =>
      obtain ⟨Ck, hCk, hbd⟩ := ih
      let θk : ℝ := max (1 - (k : ℝ) * ε) 0
      have hθk0 : 0 ≤ θk := le_max_right _ _
      have hθk1 : θk ≤ 1 := max_le (by
        have hke : 0 ≤ (k : ℝ) * ε := by positivity
        linarith) zero_le_one
      have hnext_eq : max (θk - ε) 0 = max (1 - ((k + 1 : ℕ) : ℝ) * ε) 0 := by
        dsimp only [θk]
        push_cast
        rcases le_total (1 - (k : ℝ) * ε) 0 with h | h
        · rw [max_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
        · rw [max_eq_left h]; congr 1; ring
      obtain ⟨Cu1, hCu1, hU1⟩ := h_one_step S hβ hγ rfl hθk0 hθk1 hCk (fun r hr => (hbd r hr).2)
      obtain ⟨Cv1, hCv1, hV1⟩ := h_one_step S.swap hγ hβ rfl hθk0 hθk1 hCk (fun r hr => (hbd r hr).1)
      refine ⟨max Cu1 Cv1, lt_of_lt_of_le hCu1 (le_max_left _ _), fun r hr => ?_⟩
      rw [← hnext_eq]
      exact ⟨(hU1 r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hr.1.le _)),
        (hV1 r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr.1.le _))⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  have hzero_exp : max (1 - (k₀ : ℝ) * ε) 0 = 0 := by
    refine max_eq_right ?_
    have := (div_lt_iff₀ hε_pos).mp hk₀
    linarith
  obtain ⟨C0, hC0, hbd0⟩ := h_iter k₀
  rw [hzero_exp, neg_zero] at hbd0
  refine ⟨max C0 Clog, lt_of_lt_of_le hC0 (le_max_left _ _), fun e x hx => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  by_cases hx1 : ‖x‖ ≤ 1
  · have hpair := hbd0 ‖x‖ ⟨hxn, hx1⟩
    rw [rpow_zero, mul_one] at hpair
    constructor
    · calc |score S.U e x| ≤ ρU ‖x‖ * ‖e‖ := hscore_by_ρ S e x hx
        _ ≤ C0 * ‖e‖ := mul_le_mul_of_nonneg_right hpair.1 (norm_nonneg e)
        _ ≤ max C0 Clog * ‖e‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg e)
    · have h : |score S.V e x| ≤ ρV ‖x‖ * ‖e‖ := hscore_by_ρ S.swap e x hx
      calc |score S.V e x| ≤ ρV ‖x‖ * ‖e‖ := h
        _ ≤ C0 * ‖e‖ := mul_le_mul_of_nonneg_right hpair.2 (norm_nonneg e)
        _ ≤ max C0 Clog * ‖e‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg e)
  · push Not at hx1
    constructor
    · calc |score S.U e x| ≤ ClogU * ‖e‖ / ‖x‖ := hClogU e x hx
        _ ≤ ClogU * ‖e‖ := div_le_self (mul_nonneg hClogU_pos.le (norm_nonneg e)) hx1.le
        _ ≤ max C0 Clog * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((le_max_left ClogU ClogV).trans (le_max_right C0 Clog)) (norm_nonneg e)
    · have h : |score S.V e x| ≤ ClogV * ‖e‖ / ‖x‖ := hClogV e x hx
      calc |score S.V e x| ≤ ClogV * ‖e‖ / ‖x‖ := h
        _ ≤ ClogV * ‖e‖ := div_le_self (mul_nonneg hClogV_pos.le (norm_nonneg e)) hx1.le
        _ ≤ max C0 Clog * ‖e‖ :=
            mul_le_mul_of_nonneg_right ((le_max_right ClogU ClogV).trans (le_max_right C0 Clog)) (norm_nonneg e)

/-- Translation mode `score S.U e` as an element of `Lp ℝ 2 S.probU` when `E.β = 0, E.γ = 0`. -/
lemma score_memLp (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) :
    MemLp (score S.U e) 2 S.probU := by
  have := S.neZero
  have := S.probU_prob
  have := S.probU_nullSingleton
  obtain ⟨M, hM, hbdd⟩ := S.score_bdd hβ hγ
  have hmeas : Measurable (score S.U e) :=
    (S.score_continuousOn e).measurable_of_countable_compl (by simp)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (M * ‖e‖) ?_
  filter_upwards [S.probU.ae_ne 0] with x hx
  rw [Real.norm_eq_abs]
  exact (hbdd e x hx).1

def transMode (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) : Lp ℝ 2 S.probU :=
  (S.score_memLp hβ hγ e).toLp (score S.U e)

lemma transMode_ae (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) :
    (S.transMode hβ hγ e : Space n → ℝ) =ᵐ[S.probU] score S.U e :=
  (S.score_memLp hβ hγ e).coeFn_toLp

/-- Linear translation-mode map `τ : Space n →ₗ[ℝ] Lp ℝ 2 S.probU`. -/
def transLinear (hβ : E.β = 0) (hγ : E.γ = 0) : Space n →ₗ[ℝ] Lp ℝ 2 S.probU where
  toFun := S.transMode hβ hγ
  map_add' e₁ e₂ := by
    have := S.neZero
    have := S.probU_nullSingleton
    apply Lp.ext
    filter_upwards [S.transMode_ae hβ hγ (e₁ + e₂), Lp.coeFn_add (S.transMode hβ hγ e₁) (S.transMode hβ hγ e₂),
      S.transMode_ae hβ hγ e₁, S.transMode_ae hβ hγ e₂, S.probU.ae_ne 0] with x hx hadd h1 h2 hx0
    rw [hx, hadd, Pi.add_apply, h1, h2, S.score_eq_radial hx0, S.score_eq_radial hx0, S.score_eq_radial hx0]
    unfold translation
    rw [inner_add_left]
    ring
  map_smul' c e := by
    have := S.neZero
    have := S.probU_nullSingleton
    apply Lp.ext
    filter_upwards [S.transMode_ae hβ hγ (c • e), Lp.coeFn_smul c (S.transMode hβ hγ e),
      S.transMode_ae hβ hγ e, S.probU.ae_ne 0] with x hx hsm h1 hx0
    rw [hx, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, S.score_eq_radial hx0, S.score_eq_radial hx0]
    unfold translation
    rw [real_inner_smul_left]
    ring

lemma transLinear_odd (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) :
    S.reflectIso e (S.transLinear hβ hγ e) = -S.transLinear hβ hγ e := by
  have := S.neZero
  have := S.probU_nullSingleton
  apply Lp.ext
  have h1 := S.reflectIso_ae e (S.transMode hβ hγ e)
  have h2 := (S.mp_reflectU e).quasiMeasurePreserving.ae (S.transMode_ae hβ hγ e)
  filter_upwards [h1, h2, Lp.coeFn_neg (S.transMode hβ hγ e), S.transMode_ae hβ hγ e, S.probU.ae_ne 0]
    with x hx1 hx2 hneg hx3 hx0
  change (S.reflectIso e (S.transMode hβ hγ e)) x = (-S.transMode hβ hγ e) x
  rw [hx1, hx2, hneg, Pi.neg_apply, hx3, S.score_odd hx0]

lemma transLinear_mem_linKer (hβ : E.β = 0) (hγ : E.γ = 0) (e : Space n) :
    S.transLinear hβ hγ e ∈ S.linKer := by
  by_cases he : e = 0
  · subst he; rw [map_zero]; exact S.linKer.zero_mem
  have := S.neZero
  have := S.probU_prob
  have := S.probV_prob
  have := S.probU_nullSingleton
  have := S.probV_nullSingleton
  -- Define the right translation mode `τV ∈ Lp ℝ 2 S.probV`
  have hτV_mem : MemLp (score S.V e) 2 S.probV := by
    have h := S.swap.score_memLp hγ hβ e
    rwa [S.swap_probU] at h
  let τV : Lp ℝ 2 S.probV := hτV_mem.toLp (score S.V e)
  have hτV_ae : (τV : Space n → ℝ) =ᵐ[S.probV] score S.V e := hτV_mem.coeFn_toLp
  have hτV_odd : S.reflectIsoV e τV = -τV := by
    apply Lp.ext
    have h1 := S.reflectIsoV_ae e τV
    have h2 := (S.mp_reflectV e).quasiMeasurePreserving.ae hτV_ae
    filter_upwards [h1, h2, Lp.coeFn_neg τV, hτV_ae, S.probV.ae_ne 0] with y hy1 hy2 hneg hy3 hy0
    rw [hy1, hy2, hneg, Pi.neg_apply, hy3]
    exact S.swap.score_odd hy0
  -- Left linearized equation: `τU = E.Q • S.fullOp τV`
  have hleft : S.transLinear hβ hγ e = E.Q • S.fullOp τV := by
    have hdiff_odd : S.reflectIso e (S.transLinear hβ hγ e - E.Q • S.fullOp τV) =
        -(S.transLinear hβ hγ e - E.Q • S.fullOp τV) := by
      rw [map_sub, map_smul, S.transLinear_odd hβ hγ e, S.reflectIso_fullOp, hτV_odd, map_neg, smul_neg]
      abel
    apply sub_eq_zero.mp
    refine S.ae_zero_of_odd_half_zero he hdiff_odd ?_
    filter_upwards [ae_restrict_mem (half_measurable e),
      ae_restrict_of_ae (Lp.coeFn_sub (S.transLinear hβ hγ e) (E.Q • S.fullOp τV)),
      ae_restrict_of_ae (S.transMode_ae hβ hγ e),
      ae_restrict_of_ae (Lp.coeFn_smul E.Q (S.fullOp τV)),
      ae_restrict_of_ae (S.fullOp_represents τV)] with x hx hsub hτU hsm hrep
    have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
    change (S.transLinear hβ hγ e - E.Q • S.fullOp τV) x = 0
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul]
    change (S.transMode hβ hγ e) x - E.Q * (S.fullOp τV) x = 0
    rw [hτU, hrep.2]
    have hodd_V : ∀ᵐ y ∂S.probV, τV (σ e y) = -τV y := by
      filter_upwards [S.reflectIsoV_ae e τV, Lp.coeFn_neg τV] with y hy1 hy2
      rw [hτV_odd] at hy1; exact hy1.symm.trans hy2
    have hfold := integral_odd_fold (S.mp_reflectV e) (S.probV_hyperplane_zero he) hrep.1 hodd_V
    rw [hfold]
    have hker : (∫ y in half e, (S.fullKernel x y - S.fullKernel x (σ e y)) * τV y ∂S.probV) =
        applyK (S.probV.restrict (half e)) (conditional S.l E.β E.γ S.mass S.U S.V e) (score S.V e) x := by
      dsimp only [applyK]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae hτV_ae] with y hy hyV
      have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
      rw [S.conditional_eq_sub_fullKernel hx0 hy0, hyV]
    rw [hker]
    have hid := (S.score_identity_left hx).2.2.2.2.2
    have hb0 : E.β * bVec e x = 0 := by rw [hβ, zero_mul]
    have hg0 : E.γ * applyK (S.probV.restrict (half e))
        (conditional S.l E.β E.γ S.mass S.U S.V e) (bVec e) x = 0 := by rw [hγ, zero_mul]
    linarith
  -- Right linearized equation: `τV = E.P • (S.fullOp†) (S.transLinear hβ hγ e)`
  have hright : τV = E.P • (S.fullOp†) (S.transLinear hβ hγ e) := by
    have hdiff_odd : S.reflectIsoV e (τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) =
        -(τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) := by
      rw [map_sub, map_smul, hτV_odd, S.reflectIsoV_fullOp_adj, S.transLinear_odd hβ hγ e, map_neg, smul_neg]
      abel
    have hae_zero_V : ∀ {u : Lp ℝ 2 S.probV}, S.reflectIsoV e u = -u →
        (u : Space n → ℝ) =ᵐ[S.probV.restrict (half e)] 0 → u = 0 := fun {u} hu_odd hu_half => by
      have hu_odd_ae : ∀ᵐ y ∂S.probV, u (σ e y) = -u y := by
        filter_upwards [S.reflectIsoV_ae e u, Lp.coeFn_neg u] with y hy1 hy2
        rw [hu_odd] at hy1; exact hy1.symm.trans hy2
      have hsq_even : ∀ᵐ y ∂S.probV, u (σ e y) ^ 2 = u y ^ 2 :=
        hu_odd_ae.mono fun y hy => by rw [hy, neg_sq]
      have hsq_int : Integrable (fun y => u y ^ 2) S.probV := by
        have := (Lp.memLp u).integrable_sq
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hhalf := integral_half_of_even (S.mp_reflectV e) (S.probV_hyperplane_zero he) hsq_int hsq_even
      have hhalf0 : (∫ y in half e, u y ^ 2 ∂S.probV) = 0 := by
        refine integral_eq_zero_of_ae (hu_half.mono fun y hy => ?_)
        have hy' : u y = 0 := hy; simp [hy']
      have hfull0 : (∫ y, u y ^ 2 ∂S.probV) = 0 := by linarith
      have hnorm0 : ‖u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine (integral_congr_ae (.of_forall fun y => ?_)).trans hfull0
        rw [RCLike.inner_apply, conj_trivial, sq]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    apply sub_eq_zero.mp
    refine hae_zero_V hdiff_odd ?_
    filter_upwards [ae_restrict_mem (half_measurable e),
      ae_restrict_of_ae (Lp.coeFn_sub τV (E.P • (S.fullOp†) (S.transLinear hβ hγ e))),
      ae_restrict_of_ae hτV_ae,
      ae_restrict_of_ae (Lp.coeFn_smul E.P ((S.fullOp†) (S.transLinear hβ hγ e))),
      ae_restrict_of_ae (S.fullOp_adj_represents (S.transLinear hβ hγ e))] with y hy hsub hτVy hsm hrep
    have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
    change (τV - E.P • (S.fullOp†) (S.transLinear hβ hγ e)) y = 0
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hτVy, hrep.2]
    have hodd_U : ∀ᵐ x ∂S.probU, (S.transLinear hβ hγ e) (σ e x) = -(S.transLinear hβ hγ e) x := by
      filter_upwards [S.reflectIso_ae e (S.transLinear hβ hγ e), Lp.coeFn_neg (S.transLinear hβ hγ e)] with x hx1 hx2
      rw [S.transLinear_odd hβ hγ e] at hx1; exact hx1.symm.trans hx2
    have hfold := integral_odd_fold (S.mp_reflectU e) (S.probU_hyperplane_zero he) hrep.1 hodd_U
    rw [hfold]
    have hker : (∫ x in half e, (Function.swap S.fullKernel y x - Function.swap S.fullKernel y (σ e x)) *
          (S.transLinear hβ hγ e) x ∂S.probU) =
        applyK (S.probU.restrict (half e)) (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (score S.U e) y := by
      dsimp only [applyK]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae (S.transMode_ae hβ hγ e)] with x hx hxU
      have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
      dsimp only [Function.swap, flip]
      rw [show (S.transLinear hβ hγ) e = S.transMode hβ hγ e from rfl,
        S.conditional_eq_sub_fullKernel hx0 hy0, hxU]
      congr 1
      -- `S.fullKernel x (σ e y) = S.fullKernel (σ e x) y` by `σ e` symmetry!
      have hsym : S.fullKernel (σ e x) y = S.fullKernel x (σ e y) := by
        unfold fullKernel MovingPlanes.conditionalKernel riesz
        have hdist : ‖σ e x - y‖ = ‖x - σ e y‖ := by
          calc ‖σ e x - y‖ = ‖σ e (σ e x - y)‖ := ((σ e).norm_map _).symm
            _ = ‖x - σ e y‖ := by rw [map_sub, OddReflection.reflect_twice]
        rw [S.physU.2.1.1 ((σ e).norm_map x), S.physV.2.1.1 ((σ e).norm_map y),
          (σ e).norm_map x, (σ e).norm_map y, hdist]
      rw [hsym]
    rw [hker]
    have hid := (S.score_identity_right hy).2.2.2.2.2
    have hg0 : E.γ * bVec e y = 0 := by rw [hγ, zero_mul]
    have hb0 : E.β * applyK (S.probU.restrict (half e))
        (flip (conditional S.l E.β E.γ S.mass S.U S.V e)) (bVec e) y = 0 := by rw [hβ, zero_mul]
    linarith
  rw [S.mem_linKer_iff]
  conv_lhs => rw [hleft, hright]
  rw [map_smul, smul_smul, mul_comm E.Q E.P]

/-- Concrete `OddReflection.System` on `Lp ℝ 2 S.probU` for any unweighted centered solution
(`E.β = 0, E.γ = 0`), valid for ALL `0 < E.α < n`! -/
def unweightedSystem (hβ : E.β = 0) (hγ : E.γ = 0) :
    OddReflection.System (Space n) (Lp ℝ 2 S.probU) where
  ker := S.linKer
  R := S.reflectIso
  τ := S.transLinear hβ hγ
  twice := S.reflectIso_twice
  invariant := fun e v hv => S.linKer_invariant e v hv
  derivative := S.transLinear_mem_linKer hβ hγ
  odd := S.transLinear_odd hβ hγ
  chamber := fun e he v hv hodd => by
    have := S.neZero
    have := S.probU_prob
    have := S.probV_prob
    have := S.probU_nullSingleton
    have := S.probV_nullSingleton
    have hP : 0 < E.P := S.ids.P_pos
    have hQ : 0 < E.Q := S.ids.Q_pos
    have hPQ : 0 < E.P * E.Q := mul_pos hP hQ
    let μh : Measure (Space n) := S.probU.restrict (half e)
    let νh : Measure (Space n) := S.probV.restrict (half e)
    let K : Space n → Space n → ℝ := conditional S.l 0 0 S.mass S.U S.V e
    have hK_eq : K = conditional S.l E.β E.γ S.mass S.U S.V e := by rw [hβ, hγ]
    let G : Space n → Space n → ℝ := OddReflection.gram S.probV S.l S.mass (E.P * E.Q) S.U S.V e
    let X : Space n → ℝ := score S.U e
    let Y : Space n → ℝ := score S.V e
    let τe : Lp ℝ 2 S.probU := S.transLinear hβ hγ e
    have hX_meas : Measurable X := (S.score_continuousOn e).measurable_of_countable_compl (by simp)
    have hY_meas : Measurable Y := (S.swap.score_continuousOn e).measurable_of_countable_compl (by simp)
    have hK_meas : Measurable (Function.uncurry K) := by rw [hK_eq]; exact S.conditional_measurable e
    have hK_pos : ∀ x ∈ half e, ∀ y ∈ half e, x ≠ y → 0 < K x y := fun x hx y hy hxy =>
      conditional_pos hx hy hxy S.l_pos S.mass_pos
        (S.regU.pos x (by intro h0; simp [half, h0] at hx))
        (S.regV.pos y (by intro h0; simp [half, h0] at hy))
    have hX_pos : ∀ᵐ x ∂μh, 0 < X x :=
      (ae_restrict_mem (half_measurable e)).mono fun x hx => (S.score_identity_left hx).1
    have hY_pos : ∀ᵐ y ∂νh, 0 < Y y :=
      (ae_restrict_mem (half_measurable e)).mono fun y hy => (S.score_identity_right hy).1
    -- Score identities at `β = γ = 0`
    have hX_id : ∀ x ∈ half e, Integrable (fun y => K x y * Y y) νh ∧
        X x = E.Q * applyK νh K Y x := fun x hx => by
      have h := S.score_identity_left hx
      rw [← hK_eq] at h
      have heq := h.2.2.2.2.2
      rw [hβ, hγ, zero_mul, zero_mul, zero_add, add_zero] at heq
      exact ⟨h.2.2.2.1, heq⟩
    have hY_id : ∀ y ∈ half e, Integrable (fun x => flip K y x * X x) μh ∧
        Y y = E.P * applyK μh (flip K) X y := fun y hy => by
      have h := S.score_identity_right hy
      rw [← hK_eq] at h
      have heq := h.2.2.2.2.2
      rw [hβ, hγ, zero_mul, zero_mul, zero_add, add_zero] at heq
      exact ⟨h.2.2.2.1, heq⟩
    -- 1. Two-step kernel positivity via 3-variable Tonelli on `K x y * K z y`
    have hG_symm : ∀ x z, G x z = G z x := fun x z => by
      unfold G OddReflection.gram; congr 1
      exact integral_congr_ae (.of_forall fun y => by ring)
    have hG_flip : flip G = G := by funext x z; exact hG_symm z x
    have hG_pos : ∀ᵐ x ∂μh, ∀ᵐ z ∂μh, 0 < G x z := by
      let P3 : (Space n × Space n) × Space n → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ((half e).indicator (fun x => K x p.2) p.1.1 *
          (half e).indicator (fun z => K z p.2) p.1.2)
      have hP3_meas : Measurable P3 := by
        have hm1 : Measurable (fun p : (Space n × Space n) × Space n => K p.1.1 p.2) :=
          hK_meas.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)
        have hm2 : Measurable (fun p : (Space n × Space n) × Space n => K p.1.2 p.2) :=
          hK_meas.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd)
        have h1 : Measurable (fun p : (Space n × Space n) × Space n =>
            (half e).indicator (fun x => K x p.2) p.1.1) := by
          have : (fun p : (Space n × Space n) × Space n => (half e).indicator (fun x => K x p.2) p.1.1) =
              ((fun p : (Space n × Space n) × Space n => p.1.1) ⁻¹' half e).indicator
                (fun p => K p.1.1 p.2) := by
            funext p; by_cases h : p.1.1 ∈ half e <;> simp [h]
          rw [this]
          exact hm1.indicator (half_measurable e |>.preimage (measurable_fst.comp measurable_fst))
        have h2 : Measurable (fun p : (Space n × Space n) × Space n =>
            (half e).indicator (fun z => K z p.2) p.1.2) := by
          have : (fun p : (Space n × Space n) × Space n => (half e).indicator (fun z => K z p.2) p.1.2) =
              ((fun p : (Space n × Space n) × Space n => p.1.2) ⁻¹' half e).indicator
                (fun p => K p.1.2 p.2) := by
            funext p; by_cases h : p.1.2 ∈ half e <;> simp [h]
          rw [this]
          exact hm2.indicator (half_measurable e |>.preimage (measurable_snd.comp measurable_fst))
        exact ENNReal.measurable_ofReal.comp (h1.mul h2)
      have hcol_le1 : ∀ᵐ y ∂νh, (∫⁻ x, ENNReal.ofReal ((half e).indicator (fun x => K x y) x) ∂μh) ≤ 1 := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        have hrow1 := (S.swap.fullKernel_row hy0).2.2
        rw [S.swap_probV] at hrow1
        calc (∫⁻ x, ENNReal.ofReal ((half e).indicator (fun x => K x y) x) ∂μh)
            ≤ ∫⁻ x, ‖S.swap.fullKernel y x‖ₑ ∂S.probU := by
              refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral (half e) _)
              filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
              have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
              rw [indicator_of_mem hx, S.fullKernel_swap x y,
                Real.enorm_eq_ofReal (S.fullKernel_nonneg_of_ne hx0 hy0)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hK_eq, S.conditional_eq_sub_fullKernel hx0 hy0]
              have hσ0 : σ e y ≠ 0 := by intro h0; exact hy0 ((σ e).map_eq_zero_iff.mp h0)
              exact sub_le_self _ (S.fullKernel_nonneg_of_ne hx0 hσ0)
          _ = 1 := hrow1
      have htot_lt : (∫⁻ p, ∫⁻ y, P3 (p, y) ∂νh ∂(μh.prod μh)) < ∞ := by
        rw [lintegral_lintegral_swap hP3_meas.aemeasurable]
        have hprod_eq : ∀ᵐ y ∂νh, (∫⁻ p, P3 (p, y) ∂(μh.prod μh)) ≤ 1 := by
          filter_upwards [ae_restrict_mem (half_measurable e), hcol_le1] with y hy hle1
          have hfx : Measurable (fun x => ENNReal.ofReal ((half e).indicator (fun x => K x y) x)) :=
            ENNReal.measurable_ofReal.comp ((hK_meas.comp (measurable_id.prodMk (measurable_const (a := y)))).indicator (half_measurable e))
          have hmul_ae : ∀ᵐ p ∂(μh.prod μh), P3 (p, y) =
              ENNReal.ofReal ((half e).indicator (fun x => K x y) p.1) *
                ENNReal.ofReal ((half e).indicator (fun z => K z y) p.2) := by
            filter_upwards [Measure.quasiMeasurePreserving_fst.ae (μh.ae_ne y),
              Measure.quasiMeasurePreserving_snd.ae (μh.ae_ne y)] with p hp1 hp2
            dsimp only [P3]
            by_cases h1 : p.1 ∈ half e
            · by_cases h2 : p.2 ∈ half e
              · rw [indicator_of_mem h1, indicator_of_mem h2]
                exact ENNReal.ofReal_mul (hK_pos _ h1 _ hy hp1).le
              · simp [indicator_of_notMem h2]
            · simp [indicator_of_notMem h1]
          rw [lintegral_congr_ae hmul_ae, lintegral_prod_mul hfx.aemeasurable hfx.aemeasurable]
          calc (∫⁻ x, ENNReal.ofReal ((half e).indicator (fun x => K x y) x) ∂μh) *
                (∫⁻ z, ENNReal.ofReal ((half e).indicator (fun z => K z y) z) ∂μh)
              ≤ 1 * 1 := mul_le_mul' hle1 hle1
            _ = 1 := mul_one 1
        calc (∫⁻ y, ∫⁻ p, P3 (p, y) ∂(μh.prod μh) ∂νh)
            ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂νh := lintegral_mono_ae hprod_eq
          _ = νh univ := lintegral_one
          _ < ∞ := measure_lt_top νh univ
      have hfin_prod : ∀ᵐ p ∂(μh.prod μh), (∫⁻ y, P3 (p, y) ∂νh) < ∞ :=
        ae_lt_top hP3_meas.lintegral_prod_right' htot_lt.ne
      have hfin_curried : ∀ᵐ x ∂μh, ∀ᵐ z ∂μh, (∫⁻ y, P3 ((x, z), y) ∂νh) < ∞ :=
        Measure.ae_ae_of_ae_prod hfin_prod
      filter_upwards [ae_restrict_mem (half_measurable e), hfin_curried] with x hx hfx
      filter_upwards [ae_restrict_mem (half_measurable e), hfx] with z hz hfin
      have hint_xz : IntegrableOn (fun y => K x y * K z y) (half e) S.probV := by
        have hm : Measurable (fun y => K x y * K z y) :=
          (hK_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
            (hK_meas.comp ((measurable_const (a := z)).prodMk measurable_id))
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hcongr : (∫⁻ y, ‖K x y * K z y‖ₑ ∂νh) = ∫⁻ y, P3 ((x, z), y) ∂νh := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
          dsimp only [P3]
          rw [indicator_of_mem hx, indicator_of_mem hz,
            Real.enorm_eq_ofReal (mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le)]
        rwa [hcongr]
      exact OddReflection.two_step_pos hx hz S.l_pos S.mass_pos hPQ
        (fun y hy => S.regU.pos y (by intro h0; simp [half, h0] at hy))
        (fun y hy => S.regV.pos y (by intro h0; simp [half, h0] at hy))
        (S.probV_half_ne_zero he) hint_xz
    -- 2. Energy & pairing identities on `half e`
    let Msc : ℝ := (S.score_bdd hβ hγ).choose
    have hbdd_sc : ∀ (e x : Space n), x ≠ 0 → |score S.U e x| ≤ Msc * ‖e‖ ∧ |score S.V e x| ≤ Msc * ‖e‖ :=
      (S.score_bdd hβ hγ).choose_spec.2
    have hX_sq_full : Integrable (fun x => X x * X x) S.probU := by
      refine Integrable.of_bound (hX_meas.mul hX_meas).aestronglyMeasurable ((Msc * ‖e‖) ^ 2) ?_
      filter_upwards [S.probU.ae_ne 0] with x hx
      rw [Real.norm_eq_abs, abs_mul, ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd_sc e x hx).1 2
    have hX_norm : (∫ x, X x * X x ∂μh) = ⟪τe, τe⟫_ℝ / 2 := by
      have heven : ∀ᵐ x ∂S.probU, X (σ e x) * X (σ e x) = X x * X x :=
        (S.probU.ae_ne 0).mono fun x hx => by dsimp only [X]; rw [S.score_odd hx]; ring
      rw [integral_half_of_even (S.mp_reflectU e) (S.probU_hyperplane_zero he) hX_sq_full heven]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [S.transMode_ae hβ hγ e] with x hx
      dsimp only [τe, X]
      rw [show (S.transLinear hβ hγ) e = S.transMode hβ hγ e from rfl,
        RCLike.inner_apply, conj_trivial, hx]
    have hv_odd_ae : ∀ᵐ x ∂S.probU, v (σ e x) = -v x := by
      filter_upwards [S.reflectIso_ae e v, Lp.coeFn_neg v] with x hx1 hx2
      rw [hodd] at hx1; exact hx1.symm.trans hx2
    have hXv_full : Integrable (fun x => X x * v x) S.probU := by
      have hv_int : Integrable (fun x => v x) S.probU := (Lp.memLp v).integrable one_le_two
      refine (hv_int.norm.const_mul (Msc * ‖e‖)).mono' (hX_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
      filter_upwards [S.probU.ae_ne 0] with x hx
      rw [norm_mul, Real.norm_eq_abs (X x)]
      exact mul_le_mul_of_nonneg_right (hbdd_sc e x hx).1 (norm_nonneg _)
    have hXabs_full : Integrable (fun x => X x * |v x|) S.probU := by
      have hv_int : Integrable (fun x => |v x|) S.probU := ((Lp.memLp v).integrable one_le_two).abs
      refine (hv_int.const_mul (Msc * ‖e‖)).mono'
        (hX_meas.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))) ?_
      filter_upwards [S.probU.ae_ne 0] with x hx
      rw [norm_mul, Real.norm_eq_abs (X x), Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hbdd_sc e x hx).1 (abs_nonneg _)
    have hpair : (∫ x, X x * v x ∂μh) = ⟪τe, v⟫_ℝ / 2 := by
      have heven : ∀ᵐ x ∂S.probU, X (σ e x) * v (σ e x) = X x * v x := by
        filter_upwards [S.probU.ae_ne 0, hv_odd_ae] with x hx hvo
        dsimp only [X]; rw [S.score_odd hx, hvo]; ring
      rw [integral_half_of_even (S.mp_reflectU e) (S.probU_hyperplane_zero he) hXv_full heven]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [S.transMode_ae hβ hγ e] with x hx
      dsimp only [τe, X]
      rw [show (S.transLinear hβ hγ) e = S.transMode hβ hγ e from rfl,
        RCLike.inner_apply, conj_trivial, hx, mul_comm]
    -- 3. `RowData μh G X v` via 3-variable Tonelli!
    let vm : Space n → ℝ := (Lp.aestronglyMeasurable v).mk v
    have hvm_meas : Measurable vm := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hvm_ae : (v : Space n → ℝ) =ᵐ[S.probU] vm := (Lp.aestronglyMeasurable v).ae_eq_mk
    have hG_meas : Measurable (Function.uncurry G) := by
      have hprod_m : Measurable (fun p : (Space n × Space n) × Space n => K p.1.1 p.2 * K p.1.2 p.2) :=
        (hK_meas.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)).mul
          (hK_meas.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd))
      have hint_m : Measurable (fun p : Space n × Space n => ∫ y, K p.1 y * K p.2 y ∂νh) :=
        hprod_m.stronglyMeasurable.integral_prod_right'.measurable
      exact measurable_const.mul hint_m
    -- Adjoint eigenfunction: `applyK μh G X x = X x` for EVERY `x ∈ half e`!
    have hadj_pt : ∀ x ∈ half e, applyK μh G X x = X x := fun x hx => by
      have hXp : 0 < X x := (S.score_identity_left hx).1
      let A : Space n × Space n → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ((E.P * E.Q) * K x p.2 * K p.1 p.2 * ((half e).indicator X p.1))
      have hA_meas : Measurable A := ENNReal.measurable_ofReal.comp
        (((measurable_const.mul (hK_meas.comp ((measurable_const (a := x)).prodMk measurable_snd))).mul
          (hK_meas.comp (measurable_fst.prodMk measurable_snd))).mul
          ((hX_meas.indicator (half_measurable e)).comp measurable_fst))
      have hswapA : (∫⁻ z, ∫⁻ y, A (z, y) ∂νh ∂μh) = ∫⁻ y, ∫⁻ z, A (z, y) ∂μh ∂νh :=
        lintegral_lintegral_swap hA_meas.aemeasurable
      have hrhsA : (∫⁻ y, ∫⁻ z, A (z, y) ∂μh ∂νh) = ENNReal.ofReal (X x) := by
        have hinner : ∀ᵐ y ∂νh, (∫⁻ z, A (z, y) ∂μh) = ENNReal.ofReal (E.Q * (K x y * Y y)) := by
          filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
          have hKp : 0 < K x y := hK_pos x hx y hy (Ne.symm hyx)
          have hc_nn : 0 ≤ E.Q * K x y := mul_nonneg hQ.le hKp.le
          have hcongr : (∫⁻ z, A (z, y) ∂μh) =
              ENNReal.ofReal (E.Q * K x y) * ∫⁻ z, ENNReal.ofReal (E.P * (flip K y z * X z)) ∂μh := by
            have hm_z : AEMeasurable (fun z => ENNReal.ofReal (E.P * (flip K y z * X z))) μh :=
              (ENNReal.measurable_ofReal.comp (measurable_const.mul
                ((hK_meas.comp (measurable_id.prodMk (measurable_const (a := y)))).mul hX_meas))).aemeasurable
            rw [← lintegral_const_mul'' _ hm_z]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
            dsimp only [A, flip]
            rw [indicator_of_mem hz, ← ENNReal.ofReal_mul hc_nn]
            congr 1; ring
          rw [hcongr]
          have hnn_z : 0 ≤ᵐ[μh] fun z => E.P * (flip K y z * X z) := by
            filter_upwards [ae_restrict_mem (half_measurable e), μh.ae_ne y] with z hz hzy
            exact mul_nonneg hP.le (mul_nonneg (hK_pos z hz y hy hzy).le (S.score_identity_left hz).1.le)
          rw [← ofReal_integral_eq_lintegral_ofReal ((hY_id y hy).1.const_mul E.P) hnn_z, integral_const_mul]
          change ENNReal.ofReal (E.Q * K x y) * ENNReal.ofReal (E.P * applyK μh (flip K) X y) = _
          rw [← (hY_id y hy).2, ← ENNReal.ofReal_mul hc_nn]
          congr 1; ring
        rw [lintegral_congr_ae hinner]
        have hnn_y : 0 ≤ᵐ[νh] fun y => E.Q * (K x y * Y y) := by
          filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x] with y hy hyx
          exact mul_nonneg hQ.le (mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (S.score_identity_right hy).1.le)
        rw [← ofReal_integral_eq_lintegral_ofReal ((hX_id x hx).1.const_mul E.Q) hnn_y, integral_const_mul]
        change ENNReal.ofReal (E.Q * applyK νh K Y x) = _
        rw [← (hX_id x hx).2]
      have hfinA : (∫⁻ z, ∫⁻ y, A (z, y) ∂νh ∂μh) < ∞ := by rw [hswapA, hrhsA]; exact ENNReal.ofReal_lt_top
      have hG_int_z : ∀ᵐ z ∂μh, Integrable (fun y => K x y * K z y) νh := by
        filter_upwards [ae_restrict_mem (half_measurable e),
          ae_lt_top hA_meas.lintegral_prod_right' hfinA.ne] with z hz hfz
        have hXz : 0 < X z := (S.score_identity_left hz).1
        have hm : Measurable (fun y => K x y * K z y) :=
          (hK_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).mul
            (hK_meas.comp ((measurable_const (a := z)).prodMk measurable_id))
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hc : 0 < E.P * E.Q * X z := mul_pos hPQ hXz
        have hfac : ENNReal.ofReal (E.P * E.Q * X z) * (∫⁻ y, ‖K x y * K z y‖ₑ ∂νh) =
            ∫⁻ y, A (z, y) ∂νh := by
          rw [← lintegral_const_mul'' _ hm.aestronglyMeasurable.enorm]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
          dsimp only [A]
          rw [indicator_of_mem hz,
            Real.enorm_eq_ofReal (mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le),
            ← ENNReal.ofReal_mul hc.le]
          congr 1; ring
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hfac
        exact hfz.ne hfac.symm
      have hlhsA : (∫⁻ z, ENNReal.ofReal (G x z * X z) ∂μh) = ENNReal.ofReal (X x) := by
        rw [← hrhsA, ← hswapA]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), hG_int_z] with z hz hiz
        have hXz : 0 < X z := (S.score_identity_left hz).1
        have hnn_y : 0 ≤ᵐ[νh] fun y => K x y * K z y := by
          filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
          exact mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le
        have hrew : G x z * X z = (E.P * E.Q * X z) * ∫ y, K x y * K z y ∂νh := by
          unfold G OddReflection.gram; ring
        rw [hrew, ENNReal.ofReal_mul (mul_pos hPQ hXz).le,
          ofReal_integral_eq_lintegral_ofReal hiz hnn_y]
        have hm_of : AEMeasurable (fun y => ENNReal.ofReal (K x y * K z y)) νh :=
          ENNReal.measurable_ofReal.comp_aemeasurable hiz.1.aemeasurable
        rw [← lintegral_const_mul'' _ hm_of]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with y _
        dsimp only [A]
        rw [indicator_of_mem hz, ← ENNReal.ofReal_mul (mul_pos hPQ hXz).le]
        congr 1; ring
      have hGX_nn : 0 ≤ᵐ[μh] fun z => G x z * X z := by
        filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
        refine mul_nonneg (mul_nonneg hPQ.le (integral_nonneg_of_ae ?_)) (S.score_identity_left hz).1.le
        filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
        exact mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le
      have hGX_int : Integrable (fun z => G x z * X z) μh := by
        refine ⟨((hG_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).mul hX_meas).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hcongr : (∫⁻ z, ‖G x z * X z‖ₑ ∂μh) = ∫⁻ z, ENNReal.ofReal (G x z * X z) ∂μh :=
          lintegral_congr_ae (hGX_nn.mono fun z hz => Real.enorm_eq_ofReal hz)
        rw [hcongr, hlhsA]; exact ENNReal.ofReal_lt_top
      have hof := ofReal_integral_eq_lintegral_ofReal hGX_int hGX_nn
      rw [hlhsA] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hGX_nn) hXp.le).mp hof
    -- 2-variable Tonelli on `X x * G x z * |v z|`!
    let Q2 : Space n × Space n → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ((half e).indicator X p.1 * G p.1 p.2 * |vm p.2|)
    have hQ2_meas : Measurable Q2 := ENNReal.measurable_ofReal.comp
      ((((hX_meas.indicator (half_measurable e)).comp measurable_fst).mul hG_meas).mul
        ((continuous_abs.measurable.comp hvm_meas).comp measurable_snd))
    have hton2 : (∫⁻ x, ∫⁻ z, Q2 (x, z) ∂μh ∂μh) = ∫⁻ z, ∫⁻ x, Q2 (x, z) ∂μh ∂μh :=
      lintegral_lintegral_swap hQ2_meas.aemeasurable
    have hG_nn_all : ∀ x ∈ half e, ∀ z ∈ half e, 0 ≤ G x z := fun x hx z hz => by
      refine mul_nonneg hPQ.le (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
      exact mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le
    have hrhsQ2 : (∫⁻ z, ∫⁻ x, Q2 (x, z) ∂μh ∂μh) = ENNReal.ofReal (∫ z, X z * |v z| ∂μh) := by
      have hinner : ∀ᵐ z ∂μh, (∫⁻ x, Q2 (x, z) ∂μh) = ENNReal.ofReal (X z * |v z|) := by
        filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae hvm_ae] with z hz hvz
        have hcongr : (∫⁻ x, Q2 (x, z) ∂μh) =
            (∫⁻ x, ENNReal.ofReal (G z x * X x) ∂μh) * ENNReal.ofReal |v z| := by
          have hm_x : AEMeasurable (fun x => ENNReal.ofReal (G z x * X x)) μh :=
            (ENNReal.measurable_ofReal.comp
              ((hG_meas.comp ((measurable_const (a := z)).prodMk measurable_id)).mul hX_meas)).aemeasurable
          rw [← lintegral_mul_const'' _ hm_x]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
          dsimp only [Q2]
          rw [indicator_of_mem hx, ← hvz, hG_symm x z, ← ENNReal.ofReal_mul' (abs_nonneg _)]
          congr 1; ring
        rw [hcongr]
        have hnn_x : 0 ≤ᵐ[μh] fun x => G z x * X x :=
          (ae_restrict_mem (half_measurable e)).mono fun x hx =>
            mul_nonneg (hG_nn_all z hz x hx) (S.score_identity_left hx).1.le
        have hint_x : Integrable (fun x => G z x * X x) μh := by
          have h1 := hadj_pt z hz
          -- Actually we know `applyK μh G X z = X z > 0`, so `G z · * X ·` CANNOT be non-integrable (else `integral_undef = 0`)!
          by_contra hni
          have h0 : applyK μh G X z = 0 := integral_undef hni
          exact (S.score_identity_left hz).1.ne' (h1.symm.trans h0)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
        change ENNReal.ofReal (applyK μh G X z) * ENNReal.ofReal |v z| = ENNReal.ofReal (X z * |v z|)
        rw [hadj_pt z hz, ← ENNReal.ofReal_mul' (abs_nonneg _)]
      rw [lintegral_congr_ae hinner]
      have hnn_z : 0 ≤ᵐ[μh] fun z => X z * |v z| :=
        hX_pos.mono fun z hz => mul_nonneg hz.le (abs_nonneg _)
      exact (ofReal_integral_eq_lintegral_ofReal hXabs_full.integrableOn hnn_z).symm
    have hfinQ2 : (∫⁻ x, ∫⁻ z, Q2 (x, z) ∂μh ∂μh) < ∞ := by
      rw [hton2, hrhsQ2]; exact ENNReal.ofReal_lt_top
    have hrow_abs : ∀ᵐ x ∂μh, Integrable (fun z => G x z * |v z|) μh := by
      filter_upwards [ae_restrict_mem (half_measurable e),
        ae_lt_top hQ2_meas.lintegral_prod_right' hfinQ2.ne] with x hx hfx
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have haesm : AEStronglyMeasurable (fun z => G x z * |v z|) μh :=
        (hG_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable.mul
          (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).restrict
      refine ⟨haesm, ?_⟩
      rw [HasFiniteIntegral]
      have hfac : ENNReal.ofReal (X x) * (∫⁻ z, ‖G x z * |v z|‖ₑ ∂μh) = ∫⁻ z, Q2 (x, z) ∂μh := by
        rw [← lintegral_const_mul'' _ haesm.enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae hvm_ae] with z hz hvz
        dsimp only [Q2]
        rw [indicator_of_mem hx, ← hvz,
          Real.enorm_eq_ofReal (mul_nonneg (hG_nn_all x hx z hz) (abs_nonneg _)),
          ← ENNReal.ofReal_mul hXp.le]
        congr 1; ring
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hXp).ne'] at hfac
      exact hfx.ne hfac.symm
    have hrow_v : ∀ᵐ x ∂μh, Integrable (fun z => G x z * v z) μh := by
      filter_upwards [ae_restrict_mem (half_measurable e), hrow_abs] with x hx habs
      refine habs.mono' ((hG_meas.comp ((measurable_const (a := x)).prodMk measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable v).restrict) ?_
      filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG_nn_all x hx z hz)]
    have himageAbs_lint : (∫⁻ x, ENNReal.ofReal (X x * applyK μh G (fun z => |v z|) x) ∂μh) =
        ENNReal.ofReal (∫ z, X z * |v z| ∂μh) := by
      rw [← hrhsQ2, ← hton2]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), hrow_abs] with x hx habs
      have hXp : 0 < X x := (S.score_identity_left hx).1
      have hnn_z : 0 ≤ᵐ[μh] fun z => G x z * |v z| :=
        (ae_restrict_mem (half_measurable e)).mono fun z hz => mul_nonneg (hG_nn_all x hx z hz) (abs_nonneg _)
      dsimp only [applyK]
      rw [ENNReal.ofReal_mul hXp.le, ofReal_integral_eq_lintegral_ofReal habs hnn_z]
      have hm_of : AEMeasurable (fun z => ENNReal.ofReal (G x z * |v z|)) μh :=
        ENNReal.measurable_ofReal.comp_aemeasurable habs.1.aemeasurable
      rw [← lintegral_const_mul'' _ hm_of]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e), ae_restrict_of_ae hvm_ae] with z hz hvz
      dsimp only [Q2]
      rw [indicator_of_mem hx, ← hvz, ← ENNReal.ofReal_mul hXp.le]
      congr 1; ring
    have himageAbs_nn : 0 ≤ᵐ[μh] fun x => X x * applyK μh G (fun z => |v z|) x := by
      filter_upwards [ae_restrict_mem (half_measurable e)] with x hx
      refine mul_nonneg (S.score_identity_left hx).1.le (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
      exact mul_nonneg (hG_nn_all x hx z hz) (abs_nonneg _)
    have himageAbs_int : Integrable (fun x => X x * applyK μh G (fun z => |v z|) x) μh := by
      have h1 : StronglyMeasurable (fun x => ∫ z, G x z * |vm z| ∂μh) :=
        (hG_meas.mul ((continuous_abs.measurable.comp hvm_meas).comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      have h2 : (fun x => X x * applyK μh G (fun z => |v z|) x) =
          fun x => X x * ∫ z, G x z * |vm z| ∂μh := by
        funext x; dsimp only [applyK]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hvm_ae] with z hvz
        rw [hvz]
      refine ⟨by rw [h2]; exact hX_meas.aestronglyMeasurable.mul h1.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ x, ‖X x * applyK μh G (fun z => |v z|) x‖ₑ ∂μh) =
          ∫⁻ x, ENNReal.ofReal (X x * applyK μh G (fun z => |v z|) x) ∂μh :=
        lintegral_congr_ae (himageAbs_nn.mono fun x hx => Real.enorm_eq_ofReal hx)
      rw [hcongr, himageAbs_lint]
      exact ENNReal.ofReal_lt_top
    have htransfer : (∫ x, X x * applyK μh G (fun z => |v z|) x ∂μh) =
        ∫ z, applyK μh (flip G) X z * |v z| ∂μh := by
      have hof := ofReal_integral_eq_lintegral_ofReal himageAbs_int himageAbs_nn
      rw [himageAbs_lint] at hof
      have hnn_z : 0 ≤ᵐ[μh] fun z => X z * |v z| := hX_pos.mono fun z hz => mul_nonneg hz.le (abs_nonneg _)
      have heq1 : (∫ x, X x * applyK μh G (fun z => |v z|) x ∂μh) = ∫ z, X z * |v z| ∂μh :=
        (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae himageAbs_nn)
          (integral_nonneg_of_ae hnn_z)).mp hof
      rw [heq1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
      rw [hG_flip, hadj_pt z hz]
    -- Fixed-point equation `applyK μh G v =ᵐ[μh] v` via Fubini on `(z, y)`!
    have hfixed : applyK μh G (fun z => v z) =ᵐ[μh] fun x => v x := by
      let w : Lp ℝ 2 S.probV := (S.fullOp†) v
      have hv_eq : v = (E.P * E.Q) • S.fullOp w := S.mem_linKer_iff.mp hv
      have hw_odd : S.reflectIsoV e w = -w := by
        dsimp only [w]; rw [S.reflectIsoV_fullOp_adj, hodd, map_neg]
      have hw_odd_ae : ∀ᵐ y ∂S.probV, w (σ e y) = -w y := by
        filter_upwards [S.reflectIsoV_ae e w, Lp.coeFn_neg w] with y hy1 hy2
        rw [hw_odd] at hy1; exact hy1.symm.trans hy2
      have hv_ae : ∀ᵐ x ∂S.probU, v x = (E.P * E.Q) * (S.fullOp w) x := by
        filter_upwards [Lp.coeFn_smul (E.P * E.Q) (S.fullOp w)] with x hx
        conv_lhs => rw [hv_eq]
        simpa [smul_eq_mul] using hx
      have hw_fold : ∀ᵐ y ∂νh, w y = ∫ z, K z y * v z ∂μh := by
        filter_upwards [ae_restrict_mem (half_measurable e),
          ae_restrict_of_ae (S.fullOp_adj_represents v)] with y hy hrep
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        rw [show w y = ((S.fullOp†) v) y from rfl, hrep.2,
          integral_odd_fold (S.mp_reflectU e) (S.probU_hyperplane_zero he) hrep.1 hv_odd_ae]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with z hz
        have hz0 : z ≠ 0 := by intro h0; simp [half, h0] at hz
        dsimp only [Function.swap]
        rw [hK_eq, S.conditional_eq_sub_fullKernel hz0 hy0]
        have hsym : S.fullKernel (σ e z) y = S.fullKernel z (σ e y) := by
          unfold fullKernel MovingPlanes.conditionalKernel riesz
          have hdist : ‖σ e z - y‖ = ‖z - σ e y‖ := by
            calc ‖σ e z - y‖ = ‖σ e (σ e z - y)‖ := ((σ e).norm_map _).symm
              _ = ‖z - σ e y‖ := by rw [map_sub, OddReflection.reflect_twice]
          rw [S.physU.2.1.1 ((σ e).norm_map z), S.physV.2.1.1 ((σ e).norm_map y),
            (σ e).norm_map z, (σ e).norm_map y, hdist]
        rw [hsym]
      have hv_fold : ∀ᵐ x ∂μh, v x = (E.P * E.Q) * ∫ y, K x y * w y ∂νh := by
        filter_upwards [ae_restrict_mem (half_measurable e),
          ae_restrict_of_ae hv_ae, ae_restrict_of_ae (S.fullOp_represents w)] with x hx hvx hrep
        have hx0 : x ≠ 0 := by intro h0; simp [half, h0] at hx
        rw [hvx, hrep.2, integral_odd_fold (S.mp_reflectV e) (S.probV_hyperplane_zero he) hrep.1 hw_odd_ae]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (half_measurable e)] with y hy
        have hy0 : y ≠ 0 := by intro h0; simp [half, h0] at hy
        rw [hK_eq, S.conditional_eq_sub_fullKernel hx0 hy0]
      -- Justify Fubini on `(z, y) ↦ K x y * K z y * v z` for a.e. `x ∂μh` from `hrow_abs` + `hG_pos`!
      filter_upwards [ae_restrict_mem (half_measurable e), hrow_abs, hv_fold, hG_pos] with x hx habs hvf hGpx
      have hfub_int : Integrable (fun p : Space n × Space n => K x p.2 * K p.1 p.2 * v p.1) (μh.prod νh) := by
        have hm : Measurable (fun p : Space n × Space n => K x p.2 * K p.1 p.2 * vm p.1) :=
          ((hK_meas.comp ((measurable_const (a := x)).prodMk measurable_snd)).mul hK_meas).mul (hvm_meas.comp measurable_fst)
        have haesm : AEStronglyMeasurable (fun p : Space n × Space n => K x p.2 * K p.1 p.2 * v p.1) (μh.prod νh) := by
          refine hm.aestronglyMeasurable.congr ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hvm_ae)] with p hp
          rw [← hp]
        refine ⟨haesm, ?_⟩
        rw [HasFiniteIntegral]
        have hlt_abs : (∫⁻ z, ENNReal.ofReal (G x z * |v z|) ∂μh) < ∞ := by
          have hnn_z : 0 ≤ᵐ[μh] fun z => G x z * |v z| :=
            (ae_restrict_mem (half_measurable e)).mono fun z hz => mul_nonneg (hG_nn_all x hx z hz) (abs_nonneg _)
          rw [← ofReal_integral_eq_lintegral_ofReal habs hnn_z]
          exact ENNReal.ofReal_lt_top
        have hton_xz : (∫⁻ p, ‖K x p.2 * K p.1 p.2 * v p.1‖ₑ ∂(μh.prod νh)) =
            ∫⁻ z, ∫⁻ y, ‖K x y * K z y * v z‖ₑ ∂νh ∂μh := lintegral_prod _ haesm.enorm
        rw [hton_xz]
        have hle_scaled : ENNReal.ofReal (E.P * E.Q) * (∫⁻ z, ∫⁻ y, ‖K x y * K z y * v z‖ₑ ∂νh ∂μh) ≤
            ∫⁻ z, ENNReal.ofReal (G x z * |v z|) ∂μh := by
          rw [← lintegral_const_mul'' _ (haesm.enorm.lintegral_prod_right')]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (half_measurable e), hGpx] with z hz hGpos_z
          have hiz_int : Integrable (fun y => K x y * K z y) νh := by
            by_contra hni
            have hG0 : G x z = 0 := by unfold G OddReflection.gram; rw [integral_undef hni, mul_zero]
            exact hGpos_z.ne' hG0
          have hnn_y : 0 ≤ᵐ[νh] fun y => K x y * K z y := by
            filter_upwards [ae_restrict_mem (half_measurable e), νh.ae_ne x, νh.ae_ne z] with y hy hyx hyz
            exact mul_nonneg (hK_pos x hx y hy (Ne.symm hyx)).le (hK_pos z hz y hy (Ne.symm hyz)).le
          have hcongr_y : (∫⁻ y, ‖K x y * K z y * v z‖ₑ ∂νh) =
              (∫⁻ y, ENNReal.ofReal (K x y * K z y) ∂νh) * ENNReal.ofReal |v z| := by
            have hm_y : AEMeasurable (fun y => ENNReal.ofReal (K x y * K z y)) νh :=
              ENNReal.measurable_ofReal.comp_aemeasurable hiz_int.1.aemeasurable
            rw [← lintegral_mul_const'' _ hm_y]
            refine lintegral_congr_ae ?_
            filter_upwards [hnn_y] with y hy
            rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hy, ENNReal.ofReal_mul hy]
          rw [hcongr_y, ← ofReal_integral_eq_lintegral_ofReal hiz_int hnn_y, ← mul_assoc,
            ← ENNReal.ofReal_mul hPQ.le,
            ← ENNReal.ofReal_mul (mul_nonneg hPQ.le (integral_nonneg_of_ae hnn_y))]
          rfl
        have hPQ_ne : ENNReal.ofReal (E.P * E.Q) ≠ 0 := (ENNReal.ofReal_pos.mpr hPQ).ne'
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top hPQ_ne] at hle_scaled
        exact hlt_abs.not_ge hle_scaled
      calc applyK μh G (fun z => v z) x
          = (E.P * E.Q) * ∫ z, (∫ y, K x y * K z y * v z ∂νh) ∂μh := by
              dsimp only [applyK, G, OddReflection.gram]
              rw [← integral_const_mul]
              refine integral_congr_ae (.of_forall fun z => ?_)
              change (E.P * E.Q * ∫ y, K x y * K z y ∂νh) * v z = E.P * E.Q * ∫ y, K x y * K z y * v z ∂νh
              rw [mul_assoc, ← integral_mul_const]
        _ = (E.P * E.Q) * ∫ y, (∫ z, K x y * K z y * v z ∂μh) ∂νh := by
              rw [integral_integral_swap hfub_int]
        _ = (E.P * E.Q) * ∫ y, K x y * w y ∂νh := by
              congr 1
              refine integral_congr_ae ?_
              filter_upwards [hw_fold] with y hy
              rw [hy, ← integral_const_mul]
              refine integral_congr_ae (.of_forall fun z => by ring)
        _ = v x := hvf.symm
    have hrows : OddReflection.RowData μh G X (fun x => v x) :=
      ⟨hrow_v, hfixed, hXv_full.integrableOn, hXabs_full.integrableOn, himageAbs_int,
       (ae_restrict_mem (half_measurable e)).mono fun x hx => by rw [hG_flip, hadj_pt x hx],
       htransfer⟩
    exact ⟨Space n, inferInstance, μh, G, X, fun x => v x, hG_pos, hX_pos,
      mt Measure.restrict_eq_zero.mp (S.probU_half_ne_zero he),
      hX_sq_full.integrableOn, hX_norm, hrows, hpair, S.ae_zero_of_odd_half_zero he hodd⟩

end CenteredSolution

/-- **Concrete unweighted non-radial nondegeneracy (discharging `Global.full_nonradial_nondegeneracy`):**
For unweighted critical HLS (`E.β = 0, E.γ = 0`) with `E.α ≤ 2` and any centered solution `S`
whose radial second eigenvalue hits the critical threshold `E.P * E.Q * (S.radialData hα).second = 1`,
the third radial eigenvalue is strictly below threshold and the full linearized kernel `S.linKer`
is `(n + 1)`-dimensional, spanned by the `n` translation modes and the radial dilation mode `S.dilationMode`. -/
theorem hls_nondegeneracy_concrete (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    (hα : E.α ≤ 2) (S : CenteredSolution E)
    (hm : E.P * E.Q * (S.radialData hα).second = 1) :
    E.P * E.Q * (S.radialData hα).third < 1 ∧
    S.linKer = LinearMap.range (OddReflection.modes (S.unweightedSystem hβ hγ) S.dilationMode) ∧
    Module.finrank ℝ S.linKer = n + 1 := by
  have h := Global.full_nonradial_nondegeneracy (sub_pos.mp S.ids.product_pos) hm
    (S.unweightedSystem hβ hγ) (S.radialSector hα)
  have hdim : Module.finrank ℝ S.linKer = Module.finrank ℝ (Space n) + 1 := h.2.2
  exact ⟨h.1, h.2.1, by simpa [Space] using hdim⟩

/-- **Concrete unweighted HLS kernel dimension (discharging `Global.hls_kernel_dimension`):** -/
theorem hls_kernel_dimension_concrete (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    (hα : E.α ≤ 2) (S : CenteredSolution E)
    (hm : E.P * E.Q * (S.radialData hα).second = 1) :
    Module.finrank ℝ S.linKer = n + 1 :=
  Global.hls_kernel_dimension (sub_pos.mp S.ids.product_pos) hm
    (S.unweightedSystem hβ hγ) (S.radialSector hα)

end ConcreteUnweightedNondegeneracy

/-! ## Section 5: `2 ≤ α < n` Weighted `TP₂` Transfer Bridge (`high_order_transfer`) -/

section HighOrderTransfer

open scoped InnerProduct

variable {n : ℕ}

/-! ### Part 5A: Sturm–Liouville ODE for the Polar Spherical Mean `Riesz.meanAngle` -/

private def maB (m : ℕ) (q t θ : ℝ) : ℝ := Riesz.shell m q t θ * (Real.cos θ - t)
private def maJ (m : ℕ) (q t : ℝ) : ℝ := ∫ θ in Icc 0 Real.pi, maB m q t θ
private def maC (m : ℕ) (q t θ : ℝ) : ℝ :=
  -Riesz.shell m q t θ - 2 * q * Riesz.shell m (q - 1) t θ * (Real.cos θ - t) ^ 2
private def maFlux (m : ℕ) (q t : ℝ) : ℝ := t ^ (m + 1) * maJ m q t

private lemma ma_angle_diff {t : ℝ} {f g : ℝ → ℝ → ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, Continuous (f x))
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ θ, ContinuousAt (Function.uncurry g) (x, θ))
    (he : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ θ, HasDerivAt (fun u => f u θ) (g x θ) x) :
    HasDerivAt (fun x => ∫ θ in Icc 0 Real.pi, f x θ) (∫ θ in Icc 0 Real.pi, g t θ) t := by
  obtain ⟨l, hl, hlt⟩ := exists_between ht.1
  obtain ⟨r, htr, hr⟩ := exists_between ht.2
  have hs : Icc l r ∈ 𝓝 t := Icc_mem_nhds hlt htr
  have sub : Icc l r ⊆ Ioo (-1 : ℝ) 1 := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  obtain ⟨d, hd⟩ := (isCompact_Icc (a := l) (b := r) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi))).exists_bound_of_continuousOn
      (f := Function.uncurry g) (fun z hz => (hg _ (sub hz.1) z.2).continuousWithinAt)
  have hgc : Continuous (g t) := continuous_iff_continuousAt.mpr fun θ =>
    (hg t ht θ).comp (f := fun y => (t, y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => d) hs ?_ (hf t ht).continuousOn.integrableOn_Icc
    hgc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with x hx using (hf x (sub hx)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ x hx using hd (x, θ) ⟨hx, hθ⟩
  · exact ae_of_all _ fun θ x hx => he x (sub hx) θ

private lemma ma_shell_cont (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    ContinuousAt (Function.uncurry (Riesz.shell m q)) (t, θ) := by
  have h : ContinuousAt (Function.uncurry Riesz.chord) (t, θ) := by
    unfold Function.uncurry Riesz.chord; fun_prop
  exact (show ContinuousAt (fun z : ℝ × ℝ => Real.sin z.2 ^ m) (t, θ) by fun_prop).mul
    (h.rpow_const (Or.inl (Riesz.chord_pos ht θ).ne'))

private lemma ma_sc (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Continuous (Riesz.shell m q t) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (ma_shell_cont m q ht θ).comp (f := fun y => (t, y)) (by fun_prop)

private lemma ma_sd (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun u => Riesz.shell m q u θ) (-2 * q * maB m (q - 1) t θ) t := by
  have d : HasDerivAt (fun u => Riesz.chord u θ) (2 * t - 2 * Real.cos θ) t := by
    convert (((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos θ) |>.const_sub 1).add
      ((hasDerivAt_id' t).pow 2) using 1 <;> first | rfl | (simp; ring)
  convert (d.rpow_const (p := q) (Or.inl (Riesz.chord_pos ht θ).ne')).const_mul (Real.sin θ ^ m)
    using 1 <;> first | rfl | (unfold maB Riesz.shell; ring)

private lemma ma_jd (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (maJ m q) (∫ θ in Icc 0 Real.pi, maC m q t θ) t := by
  apply ma_angle_diff (f := maB m q) (g := maC m q) ht
  · exact fun _ hx => (ma_sc m q hx).mul (by fun_prop)
  · intro x hx θ
    have h1 := ma_shell_cont m q hx θ
    have h2 := ma_shell_cont m (q - 1) hx θ
    have h3 : ContinuousAt (fun z : ℝ × ℝ => (Real.cos z.2 - z.1) ^ 2) (x, θ) := by fun_prop
    exact h1.neg.sub ((continuousAt_const.mul h2).mul h3)
  · intro x hx θ
    convert (ma_sd m q hx θ).mul ((hasDerivAt_id' x).const_sub (Real.cos θ))
      using 1 <;> first | rfl | (unfold maC maB; ring)

private lemma ma_md (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (Riesz.meanAngle m q) (-2 * q * maJ m (q - 1) t) t := by
  unfold maJ
  rw [← integral_const_mul]
  apply ma_angle_diff (f := Riesz.shell m q) (g := fun x θ => -2 * q * maB m (q - 1) x θ) ht
    (fun _ hx => ma_sc m q hx) _ (fun _ hx => ma_sd m q hx)
  intro x hx θ
  have h : ContinuousAt (fun z : ℝ × ℝ => Real.cos z.2 - z.1) (x, θ) := by fun_prop
  exact continuousAt_const.mul ((ma_shell_cont m (q - 1) hx θ).mul h)

private lemma ma_divergence (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (Riesz.shell (m + 1) q t)
      (((m : ℝ) + 1) * maB m q t θ + t * maC m q t θ -
        t * (-(m : ℝ) - 2 - 2 * q) * Riesz.shell m q t θ) θ := by
  have d : HasDerivAt (Riesz.chord t) (2 * t * Real.sin θ) θ := by
    convert (((Real.hasDerivAt_cos θ).const_mul (2 * t)).const_sub 1).add_const (t ^ 2)
      using 1 <;> first | rfl | ring
  convert ((Real.hasDerivAt_sin θ).pow (m + 1)).mul
      (d.rpow_const (p := q) (Or.inl (Riesz.chord_pos ht θ).ne')) using 1 <;> first | rfl | skip
  simp only [maB, maC, Riesz.shell, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show Riesz.chord t θ ^ q = Riesz.chord t θ ^ (q - 1) * Riesz.chord t θ by
    rw [Real.rpow_sub_one (Riesz.chord_pos ht θ).ne', div_mul_cancel₀ _ (Riesz.chord_pos ht θ).ne']]
  unfold Riesz.chord
  linear_combination -2 * t * q * Real.sin θ ^ m * (1 - 2 * t * Real.cos θ + t ^ 2) ^ (q - 1) *
    Real.sin_sq_add_cos_sq θ

private lemma ma_flux_deriv (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (maFlux m q)
      (t ^ m * (t * (-(m : ℝ) - 2 - 2 * q) * Riesz.meanAngle m q t)) t := by
  have hB : Continuous (maB m q t) := (ma_sc m q ht).mul (by fun_prop)
  have hC : Continuous (maC m q t) :=
    (ma_sc m q ht).neg.sub ((continuous_const.mul (ma_sc m (q - 1) ht)).mul (by fun_prop))
  let d := fun θ => ((m : ℝ) + 1) * maB m q t θ + t * maC m q t θ -
        t * (-(m : ℝ) - 2 - 2 * q) * Riesz.shell m q t θ
  have hd : Continuous d :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).sub
      (continuous_const.mul (ma_sc m q ht))
  have e : (∫ θ in Icc 0 Real.pi, d θ) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => ma_divergence m q ht θ)
        (hd.intervalIntegrable _ _)]
    simp [Riesz.shell]
  have hi : IntegrableOn (fun θ => ((m : ℝ) + 1) * maB m q t θ + t * maC m q t θ) (Icc 0 Real.pi) :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).continuousOn.integrableOn_Icc
  unfold d at e
  rw [integral_sub hi (Integrable.const_mul (ma_sc m q ht).continuousOn.integrableOn_Icc _),
    integral_add (Integrable.const_mul hB.continuousOn.integrableOn_Icc _)
      (Integrable.const_mul hC.continuousOn.integrableOn_Icc _),
    integral_const_mul, integral_const_mul, integral_const_mul] at e
  convert ((hasDerivAt_id' t).pow (m + 1)).mul (ma_jd m q ht) using 1 <;> first | rfl | skip
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ, Riesz.meanAngle, maJ]
  linear_combination -t ^ m * e

private lemma maJ_zero (m : ℕ) (q : ℝ) : maJ m q 0 = 0 := by
  have hrew : maJ m q 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m * Real.cos θ := by
    rw [maJ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [maB, Riesz.shell, Riesz.chord]
  rw [hrew]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun θ => Real.sin θ ^ m * Real.cos θ) Real.pi
    (a := (0 : ℝ)) (b := Real.pi)
  simp only [sub_self, sub_zero] at hcomp
  have hneg : (∫ θ in (0 : ℝ)..Real.pi, Real.sin (Real.pi - θ) ^ m * Real.cos (Real.pi - θ)) =
      -(∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m * Real.cos θ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
  linarith

private lemma ma_chord_split (m : ℕ) (q : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Riesz.meanAngle m q t = (1 - t ^ 2) * Riesz.meanAngle m (q - 1) t - 2 * t * maJ m (q - 1) t := by
  have h1 : IntegrableOn (fun θ => (1 - t ^ 2) * Riesz.shell m (q - 1) t θ) (Icc 0 Real.pi) :=
    (ma_sc m (q - 1) ht).continuousOn.integrableOn_Icc.const_mul _
  have h2 : IntegrableOn (fun θ => 2 * t * maB m (q - 1) t θ) (Icc 0 Real.pi) :=
    ((ma_sc m (q - 1) ht).mul (by fun_prop)).continuousOn.integrableOn_Icc.const_mul _
  unfold Riesz.meanAngle maJ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  unfold maB Riesz.shell
  rw [show Riesz.chord t θ ^ q = Riesz.chord t θ ^ (q - 1) * Riesz.chord t θ by
    rw [Real.rpow_sub_one (Riesz.chord_pos ht θ).ne', div_mul_cancel₀ _ (Riesz.chord_pos ht θ).ne']]
  unfold Riesz.chord; ring

/-- At `α = 2` (`q = -m/2`), `Riesz.meanAngle m (-m/2) t` is constant on `[0, 1)`. -/
private lemma meanAngle_eq_const_of_two (m : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Riesz.meanAngle m (-(m : ℝ) / 2) t = Riesz.meanAngle m 0 0 := by
  let q : ℝ := -(m : ℝ) / 2
  have hflux0 : ∀ u ∈ Ico (0 : ℝ) 1, maFlux m (q - 1) u = 0 := by
    intro u hu
    have hcont : ContinuousOn (maFlux m (q - 1)) (Icc 0 u) := fun x hx =>
      (ma_flux_deriv m (q - 1) ⟨by linarith [hx.1], hx.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt
    have hderiv0 : ∀ x ∈ interior (Icc 0 u), deriv (maFlux m (q - 1)) x = 0 := fun x hx => by
      have hx' : x ∈ Ioo (0 : ℝ) u := by rwa [interior_Icc] at hx
      rw [(ma_flux_deriv m (q - 1) ⟨by linarith [hx'.1], hx'.2.trans hu.2⟩).deriv]
      have hcoef : -(m : ℝ) - 2 - 2 * (q - 1) = 0 := by dsimp only [q]; ring
      rw [hcoef]; ring
    have hmono : MonotoneOn (maFlux m (q - 1)) (Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
        (fun x hx => (ma_flux_deriv m (q - 1) ⟨by linarith [(interior_subset hx : x ∈ Icc 0 u).1],
          (interior_subset hx : x ∈ Icc 0 u).2.trans_lt hu.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => (hderiv0 x hx).ge)
    have hanti : AntitoneOn (maFlux m (q - 1)) (Icc 0 u) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hcont
        (fun x hx => (ma_flux_deriv m (q - 1) ⟨by linarith [(interior_subset hx : x ∈ Icc 0 u).1],
          (interior_subset hx : x ∈ Icc 0 u).2.trans_lt hu.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => (hderiv0 x hx).le)
    have h0 : maFlux m (q - 1) 0 = 0 := by simp [maFlux]
    exact le_antisymm (h0 ▸ hanti (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1)
      (h0 ▸ hmono (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1)
  have hJ0 : ∀ u ∈ Ioo (0 : ℝ) 1, maJ m (q - 1) u = 0 := fun u hu => by
    have h := hflux0 u ⟨hu.1.le, hu.2⟩
    unfold maFlux at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hu.1.ne')
  have hcont : ContinuousOn (Riesz.meanAngle m q) (Icc 0 t) := fun x hx =>
    (ma_md m q ⟨by linarith [hx.1], hx.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
  have hderiv0 : ∀ x ∈ interior (Icc 0 t), deriv (Riesz.meanAngle m q) x = 0 := fun x hx => by
    have hx' : x ∈ Ioo (0 : ℝ) t := by rwa [interior_Icc] at hx
    rw [(ma_md m q ⟨by linarith [hx'.1], hx'.2.trans ht.2⟩).deriv, hJ0 x ⟨hx'.1, hx'.2.trans ht.2⟩, mul_zero]
  have hmono : MonotoneOn (Riesz.meanAngle m q) (Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun x hx => (ma_md m q ⟨by linarith [(interior_subset hx : x ∈ Icc 0 t).1],
        (interior_subset hx : x ∈ Icc 0 t).2.trans_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => (hderiv0 x hx).ge)
  have hanti : AntitoneOn (Riesz.meanAngle m q) (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
      (fun x hx => (ma_md m q ⟨by linarith [(interior_subset hx : x ∈ Icc 0 t).1],
        (interior_subset hx : x ∈ Icc 0 t).2.trans_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => (hderiv0 x hx).le)
  have heq0 : Riesz.meanAngle m q t = Riesz.meanAngle m q 0 :=
    le_antisymm (hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
      (hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
  rw [heq0]
  unfold Riesz.meanAngle
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  simp [Riesz.shell, Riesz.chord]

/-- Exact 2nd-order hypergeometric ODE satisfied by `f t = Riesz.meanAngle m q t / Riesz.meanAngle m 0 0`
on `Ioo 0 1` for `q = (α - (m + 2)) / 2`. -/
private lemma meanAngle_ode (m : ℕ) (α : ℝ) :
    let q := (α - ((m : ℝ) + 2)) / 2
    let f := fun t => Riesz.meanAngle m q t / Riesz.meanAngle m 0 0
    let f' := fun t => -2 * q * maJ m (q - 1) t / Riesz.meanAngle m 0 0
    let f'' := fun t => -2 * q * (∫ θ in Icc 0 Real.pi, maC m (q - 1) t θ) / Riesz.meanAngle m 0 0
    f 0 = 1 ∧ f' 0 = 0 ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f' (f'' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t ^ 2) * f'' t + (((m : ℝ) + 1) / t + (2 * α - ((m : ℝ) + 2) - 3) * t) * f' t +
        (((m : ℝ) + 2) - α) * (α - 2) * f t = 0) := by
  intro q f f' f''
  have hM0 : 0 < Riesz.meanAngle m 0 0 := Riesz.meanAngle_pos m 0 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [f]
    have h0 : Riesz.meanAngle m q 0 = Riesz.meanAngle m 0 0 := by
      unfold Riesz.meanAngle
      exact setIntegral_congr_fun measurableSet_Icc fun θ _ => by simp [Riesz.shell, Riesz.chord]
    rw [h0, div_self hM0.ne']
  · dsimp only [f']; rw [maJ_zero, mul_zero, zero_div]
  · intro t ht; exact (ma_md m q ht).div_const _
  · intro t ht; exact ((ma_jd m (q - 1) ht).const_mul (-2 * q)).div_const _
  · intro t ht
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hfl := ma_flux_deriv m (q - 1) ht1
    have hfl2 : HasDerivAt (maFlux m (q - 1))
        ((((m : ℝ) + 1) * t ^ m) * maJ m (q - 1) t +
          t ^ (m + 1) * (∫ θ in Icc 0 Real.pi, maC m (q - 1) t θ)) t := by
      have h1 := (hasDerivAt_pow (m + 1) t).mul (ma_jd m (q - 1) ht1)
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have heq_fl := hfl.unique hfl2
    have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht.1.ne'
    have hdiv_fl : ((m : ℝ) + 1) * maJ m (q - 1) t + t * (∫ θ in Icc 0 Real.pi, maC m (q - 1) t θ) =
        t * (-(m : ℝ) - 2 - 2 * (q - 1)) * Riesz.meanAngle m (q - 1) t := by
      have hmul : t ^ m * (((m : ℝ) + 1) * maJ m (q - 1) t +
          t * (∫ θ in Icc 0 Real.pi, maC m (q - 1) t θ)) =
          t ^ m * (t * (-(m : ℝ) - 2 - 2 * (q - 1)) * Riesz.meanAngle m (q - 1) t) := by
        rw [pow_succ] at heq_fl; linear_combination -heq_fl
      exact mul_left_cancel₀ htm_ne hmul
    have hsplit := ma_chord_split m q ht1
    have h1t2 : (1 - t ^ 2) * Riesz.meanAngle m (q - 1) t =
        Riesz.meanAngle m q t + 2 * t * maJ m (q - 1) t := by linarith
    dsimp only [f, f', f'']
    field_simp [hM0.ne', ht.1.ne']
    dsimp only [q] at hdiv_fl ⊢
    linear_combination (-2 * ((α - ((m : ℝ) + 2)) / 2) * (1 - t ^ 2)) * hdiv_fl +
      (2 * ((α - ((m : ℝ) + 2)) / 2) * t * (α - 2)) * h1t2

/-! ### Part 5B: Erdélyi–Kober Kernel `ekInt` and Its Matching ODE -/

private def ekBeta (a p : ℝ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ p
private def ekInt (a p w : ℝ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ p

private lemma ekBase_int {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ p) (Ioo (0 : ℝ) 1) volume := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (a - 1)) (Ioo (0 : ℝ) 1) volume := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := a - 1) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi
  refine h1.mono' (by fun_prop : Measurable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ p)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hle1 : (1 - x) ^ p ≤ 1 := by
    calc (1 - x) ^ p ≤ (1 : ℝ) ^ p := rpow_le_rpow h1x.le (by linarith [hx.1]) hp
      _ = 1 := one_rpow p
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg h1x.le _))]
  exact mul_le_of_le_one_right (rpow_nonneg hx.1.le _) hle1

private lemma ekBeta_pos {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) : 0 < ekBeta a p := by
  refine Hardy.integral_pos_on (by simp [Real.volume_Ioo]) (ekBase_int ha hp) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_pos (rpow_pos_of_pos hx.1 _) (rpow_pos_of_pos (sub_pos.mpr hx.2) _)

private lemma ekInt_pos {a p w : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hw : w ≤ 1) :
    0 < ekInt a p w := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ p) (Ioo (0 : ℝ) 1) volume := by
    let B : ℝ := (1 + |w|) ^ p
    refine ((ekBase_int ha hp).const_mul B).mono'
      (by fun_prop : Measurable (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ p)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1wx_pos : 0 < 1 - w * x := by nlinarith [hx.1, hx.2]
    have h1wx_le : 1 - w * x ≤ 1 + |w| := by
      have : -|w| ≤ w := neg_abs_le w
      nlinarith [hx.1, hx.2, abs_nonneg w]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
      (rpow_nonneg h1wx_pos.le _)), mul_comm B]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow h1wx_pos.le h1wx_le hp)
      (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
  refine Hardy.integral_pos_on (by simp [Real.volume_Ioo]) hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1wx_pos : 0 < 1 - w * x := by nlinarith [hx.1, hx.2]
  exact mul_pos (mul_pos (rpow_pos_of_pos hx.1 _) (rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    (rpow_pos_of_pos h1wx_pos _)

private lemma ekInt_deriv_step {a p r : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (k : ℕ)
    {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1 + (k : ℝ)) * (1 - x) ^ p * (1 - u * x) ^ r)
      (-r * ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1 + ((k + 1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (r - 1)) w := by
  let R : ℝ := (1 + |w|) / 2
  have hR_lt : R < 1 := by
    have : |w| < 1 := abs_lt.mpr hw
    dsimp only [R]; linarith
  have hR_gt : |w| < R := by
    have : |w| < 1 := abs_lt.mpr hw
    dsimp only [R]; linarith
  have hδ_pos : 0 < R - |w| := sub_pos.mpr hR_gt
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_lt
  have hsub_R : ∀ u ∈ ball w (R - |w|), |u| < R := fun u hu => by
    have h1 : |u - w| < R - |w| := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    calc |u| = |(u - w) + w| := by ring_nf
      _ ≤ |u - w| + |w| := abs_add_le _ _
      _ < R := by linarith
  have h1ux_bounds : ∀ u ∈ ball w (R - |w|), ∀ x ∈ Ioo (0 : ℝ) 1,
      1 - R ≤ 1 - u * x ∧ 1 - u * x ≤ 2 := fun u hu x hx => by
    have huR : |u| < R := hsub_R u hu
    have h1 : -R < u := (abs_lt.mp huR).1
    have h2 : u < R := (abs_lt.mp huR).2
    constructor <;> nlinarith [hx.1, hx.2, hR_lt]
  let F : ℝ → ℝ → ℝ := fun u x => x ^ (a - 1 + (k : ℝ)) * (1 - x) ^ p * (1 - u * x) ^ r
  let F' : ℝ → ℝ → ℝ := fun u x => -r * (x ^ (a - 1 + ((k + 1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - u * x) ^ (r - 1))
  let M_r : ℝ := |r| * max ((1 - R) ^ (r - 1)) ((2 : ℝ) ^ (r - 1))
  have hMr_nn : 0 ≤ M_r := mul_nonneg (abs_nonneg r) (le_trans (rpow_nonneg h1R_pos.le _) (le_max_left _ _))
  let bnd : ℝ → ℝ := fun x => M_r * (x ^ (a - 1) * (1 - x) ^ p)
  have hF_meas : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Eventually.of_forall fun u => (by unfold F; fun_prop : Measurable (F u)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (by unfold F'; fun_prop : Measurable (F' w)).aestronglyMeasurable
  have hF_int : Integrable (F w) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let B0 : ℝ := max ((1 - R) ^ r) ((2 : ℝ) ^ r)
    refine ((ekBase_int ha hp).const_mul B0).mono' (by unfold F; fun_prop : Measurable (F w)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hlo, hhi⟩ := h1ux_bounds w (Metric.mem_ball_self hδ_pos) x hx
    have hx_le : x ^ (a - 1 + (k : ℝ)) ≤ x ^ (a - 1) :=
      rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hr_le : (1 - w * x) ^ r ≤ B0 := by
      rcases le_total 0 r with hr0 | hr0
      · exact (rpow_le_rpow (h1R_pos.le.trans hlo) hhi hr0).trans (le_max_right _ _)
      · exact (rpow_le_rpow_of_nonpos h1R_pos hlo hr0).trans (le_max_left _ _)
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
      (rpow_nonneg (h1R_pos.le.trans hlo) _)), mul_comm B0]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hx_le (rpow_nonneg (sub_pos.mpr hx.2).le _)) hr_le
      (rpow_nonneg (h1R_pos.le.trans hlo) _) (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
  have hdom : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ u ∈ ball w (R - |w|), ‖F' u x‖ ≤ bnd x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx u hu
    obtain ⟨hlo, hhi⟩ := h1ux_bounds u hu x hx
    have hx_le : x ^ (a - 1 + ((k + 1 : ℕ) : ℝ)) ≤ x ^ (a - 1) :=
      rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (le_add_of_nonneg_right (by positivity))
    have hr_le : (1 - u * x) ^ (r - 1) ≤ max ((1 - R) ^ (r - 1)) ((2 : ℝ) ^ (r - 1)) := by
      rcases le_total 0 (r - 1) with hr0 | hr0
      · exact (rpow_le_rpow (h1R_pos.le.trans hlo) hhi hr0).trans (le_max_right _ _)
      · exact (rpow_le_rpow_of_nonpos h1R_pos hlo hr0).trans (le_max_left _ _)
    have h1ux_nn : 0 ≤ 1 - u * x := h1R_pos.le.trans hlo
    have h1x_nn : 0 ≤ 1 - x := (sub_pos.mpr hx.2).le
    have hx_nn : 0 ≤ x := hx.1.le
    dsimp only [F', bnd, M_r]
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx_nn _) (rpow_nonneg h1x_nn _))
        (rpow_nonneg h1ux_nn _))]
    calc |r| * (x ^ (a - 1 + ((k + 1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - u * x) ^ (r - 1))
        ≤ |r| * (x ^ (a - 1) * (1 - x) ^ p * max ((1 - R) ^ (r - 1)) ((2 : ℝ) ^ (r - 1))) := by
          gcongr
      _ = |r| * max ((1 - R) ^ (r - 1)) ((2 : ℝ) ^ (r - 1)) * (x ^ (a - 1) * (1 - x) ^ p) := by ring
  have hderiv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ u ∈ ball w (R - |w|), HasDerivAt (fun v => F v x) (F' u x) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx u hu
    obtain ⟨hlo, _⟩ := h1ux_bounds u hu x hx
    have hpos : 0 < 1 - u * x := h1R_pos.trans_le hlo
    have hlin : HasDerivAt (fun v : ℝ => 1 - v * x) (-x) u := by
      refine (((hasDerivAt_id' u).mul_const x).const_sub (1 : ℝ)).congr_deriv ?_
      ring
    have hrp := hlin.rpow_const (p := r) (Or.inl hpos.ne')
    have hmul := hrp.const_mul (x ^ (a - 1 + (k : ℝ)) * (1 - x) ^ p)
    refine hmul.congr_deriv ?_
    dsimp only [F']
    have hxpow : x ^ (a - 1 + (k : ℝ)) * x = x ^ (a - 1 + ((k + 1 : ℕ) : ℝ)) := by
      rw [← rpow_add_one hx.1.ne']; congr 1; push_cast; ring
    rw [← hxpow]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hδ_pos)
    hF_meas hF_int hF'_meas hdom ((ekBase_int ha hp).const_mul M_r) hderiv).2
  simpa only [F', integral_const_mul] using hres

/-- Exact hypergeometric ODE satisfied by `E t = ekInt a p (t^2) / ekBeta a p` for `a > 0, p > 0`. -/
private lemma ek_ode (m : ℕ) {α : ℝ} (hα2 : 2 < α) (hαn : α < (m : ℝ) + 2) :
    let a := (((m : ℝ) + 2) - α) / 2
    let p := α / 2 - 1
    let E := fun t => ekInt a p (t ^ 2) / ekBeta a p
    let I1 := fun w => -p * ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1 + (1 : ℕ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 1)
    let I2 := fun w => p * (p - 1) * ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1 + (2 : ℕ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 2)
    let E' := fun t => 2 * t * I1 (t ^ 2) / ekBeta a p
    let E'' := fun t => (2 * I1 (t ^ 2) + 4 * t ^ 2 * I2 (t ^ 2)) / ekBeta a p
    E 0 = 1 ∧ E' 0 = 0 ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt E (E' t) t) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt E' (E'' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t ^ 2) * E'' t + (((m : ℝ) + 1) / t + (2 * α - ((m : ℝ) + 2) - 3) * t) * E' t +
        (((m : ℝ) + 2) - α) * (α - 2) * E t = 0) := by
  intro a p E I1 I2 E' E''
  have ha : 0 < a := by dsimp only [a]; linarith
  have hp : 0 < p := by dsimp only [p]; linarith
  have hB : 0 < ekBeta a p := ekBeta_pos ha hp.le
  have hI1_deriv : ∀ w ∈ Ioo (-1 : ℝ) 1, HasDerivAt (ekInt a p) (I1 w) w := fun w hw => by
    have h := ekInt_deriv_step (a := a) (p := p) (r := p) ha hp.le 0 hw
    change HasDerivAt (fun u => ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ p * (1 - u * x) ^ p)
      (-p * ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1 + ((1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 1)) w
    simpa only [Nat.cast_zero, add_zero, zero_add] using h
  have hI2_deriv : ∀ w ∈ Ioo (-1 : ℝ) 1, HasDerivAt I1 (I2 w) w := fun w hw => by
    have h := (ekInt_deriv_step (a := a) (p := p) (r := p - 1) ha hp.le 1 hw).const_mul (-p)
    refine h.congr_deriv ?_
    dsimp only [I2]
    rw [show p - 1 - 1 = p - 2 by ring]; ring
  have hsq_mem : ∀ t ∈ Ioo (-1 : ℝ) 1, t ^ 2 ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨by nlinarith [sq_nonneg t], by nlinarith [ht.1, ht.2]⟩
  have hE1 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt E (E' t) t := fun t ht => by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h1 := HasDerivAt.comp (h := fun s : ℝ => s ^ 2) t (hI1_deriv (t ^ 2) (hsq_mem t ht)) hsq
    refine (h1.div_const (ekBeta a p)).congr_deriv ?_
    dsimp only [E']; ring
  have hE2 : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt E' (E'' t) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ => I1 (s ^ 2)) (I2 (t ^ 2) * (2 * t)) t :=
      HasDerivAt.comp (h := fun s : ℝ => s ^ 2) t (hI2_deriv (t ^ 2) (hsq_mem t ht)) hsq
    refine ((h1.mul h2).div_const (ekBeta a p)).congr_deriv ?_
    dsimp only [E'']; ring
  -- Hypergeometric ODE in `w ∈ Ioo 0 1` by FTC on `F x = x^a * (1 - x)^(p + 1) * (1 - w * x)^(p - 1)`!
  have hode_w : ∀ w ∈ Ioo (0 : ℝ) 1,
      w * (1 - w) * I2 w + ((a + p + 1) - (a - p + 1) * w) * I1 w + a * p * ekInt a p w = 0 := by
    intro w hw
    let F : ℝ → ℝ := fun x => x ^ a * (1 - x) ^ (p + 1) * (1 - w * x) ^ (p - 1)
    let F' : ℝ → ℝ := fun x => x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ (p - 2) *
      (a * (1 - x) * (1 - w * x) - (p + 1) * x * (1 - w * x) - (p - 1) * w * x * (1 - x))
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x hx => by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h1wx : 0 < 1 - w * x := by nlinarith [hw.1, hw.2, hx.1, hx.2]
      have hd1 : HasDerivAt (fun y : ℝ => y ^ a) (a * x ^ (a - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
      have hd2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (p + 1)) (-(p + 1) * (1 - x) ^ p) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id' x).const_sub (1 : ℝ)
        refine (hlin.rpow_const (p := p + 1) (Or.inl h1x.ne')).congr_deriv ?_
        rw [add_sub_cancel_right]; ring
      have hd3 : HasDerivAt (fun y : ℝ => (1 - w * y) ^ (p - 1)) (-(p - 1) * w * (1 - w * x) ^ (p - 2)) x := by
        have hlin : HasDerivAt (fun y : ℝ => 1 - w * y) (-w) x := by
          refine (((hasDerivAt_id' x).const_mul w).const_sub (1 : ℝ)).congr_deriv ?_; ring
        refine (hlin.rpow_const (p := p - 1) (Or.inl h1wx.ne')).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]; ring
      refine ((hd1.mul hd2).mul hd3).congr_deriv ?_
      dsimp only [F', Pi.mul_apply]
      have hx1 : x ^ a = x ^ (a - 1) * x := by rw [rpow_sub_one hx.1.ne', div_mul_cancel₀ _ hx.1.ne']
      have hx2 : (1 - x) ^ (p + 1) = (1 - x) ^ p * (1 - x) := rpow_add_one h1x.ne' _
      have hx3 : (1 - w * x) ^ (p - 1) = (1 - w * x) ^ (p - 2) * (1 - w * x) := by
        rw [show p - 1 = (p - 2) + 1 by ring, rpow_add_one h1wx.ne']
      rw [hx1, hx2, hx3]; ring
    have hF_t0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h := (continuousAt_rpow_const (0 : ℝ) a (Or.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [Real.zero_rpow ha.ne'] at h
      have hc2 : ContinuousAt (fun x : ℝ => (1 - x) ^ (p + 1)) (0 : ℝ) :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num : (1 - (0 : ℝ)) ≠ 0))
      have hc3 : ContinuousAt (fun x : ℝ => (1 - w * x) ^ (p - 1)) (0 : ℝ) :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by norm_num : (1 - w * (0 : ℝ)) ≠ 0))
      have h2 := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h3 := hc3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using (h1.mul h2).mul h3
    have hF_t1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ a)) :=
        (continuousAt_rpow_const (1 : ℝ) a (Or.inl one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun x : ℝ => (1 - x) ^ (p + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h := (continuousAt_rpow_const (0 : ℝ) (p + 1) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at h
        have hcsub : ContinuousAt (fun x : ℝ => 1 - x) (1 : ℝ) := by fun_prop
        have hsub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using hcsub.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        exact h.comp hsub
      have hc3 : ContinuousAt (fun x : ℝ => (1 - w * x) ^ (p - 1)) (1 : ℝ) :=
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by linarith [hw.2] : (1 - w * (1 : ℝ)) ≠ 0))
      have h3 := hc3.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using (h1.mul h2).mul h3
    have hF'_int : IntegrableOn F' (Ioo (0 : ℝ) 1) volume := by
      let B : ℝ := max ((1 - w) ^ (p - 2)) (1 : ℝ) * (a + (p + 1) + |p - 1| * w)
      refine ((ekBase_int ha hp.le).const_mul B).mono' (by unfold F'; fun_prop : Measurable F').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have h1wx_lo : 1 - w ≤ 1 - w * x := by nlinarith [hw.1, hx.2]
      have h1wx_le1 : 1 - w * x ≤ 1 := by nlinarith [hw.1, hx.1]
      have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
      have hrp_le : (1 - w * x) ^ (p - 2) ≤ max ((1 - w) ^ (p - 2)) (1 : ℝ) := by
        rcases le_total 0 (p - 2) with h2 | h2
        · exact ((rpow_le_rpow (h1w_pos.le.trans h1wx_lo) h1wx_le1 h2).trans_eq (one_rpow _)).trans (le_max_right _ _)
        · exact (rpow_le_rpow_of_nonpos h1w_pos h1wx_lo h2).trans (le_max_left _ _)
      have hpoly : |a * (1 - x) * (1 - w * x) - (p + 1) * x * (1 - w * x) - (p - 1) * w * x * (1 - x)| ≤
          a + (p + 1) + |p - 1| * w := by
        calc |a * (1 - x) * (1 - w * x) - (p + 1) * x * (1 - w * x) - (p - 1) * w * x * (1 - x)|
            ≤ |a * (1 - x) * (1 - w * x) - (p + 1) * x * (1 - w * x)| + |(p - 1) * w * x * (1 - x)| := abs_sub _ _
          _ ≤ |a * (1 - x) * (1 - w * x)| + |(p + 1) * x * (1 - w * x)| + |(p - 1) * w * x * (1 - x)| := by
              gcongr; exact abs_sub _ _
          _ = a * (1 - x) * (1 - w * x) + (p + 1) * x * (1 - w * x) + |p - 1| * w * x * (1 - x) := by
              have h1wx_nn : 0 ≤ 1 - w * x := h1w_pos.le.trans h1wx_lo
              rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha.le h1x.le) h1wx_nn),
                abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hx.1.le) h1wx_nn),
                abs_mul, abs_mul, abs_mul, abs_of_pos hw.1, abs_of_pos hx.1, abs_of_pos h1x]
          _ ≤ a * 1 * 1 + (p + 1) * 1 * 1 + |p - 1| * w * 1 * 1 := by
              have h1wx_nn : 0 ≤ 1 - w * x := h1w_pos.le.trans h1wx_lo
              have h1x_le1 : 1 - x ≤ 1 := by linarith [hx.1]
              have hx_le1 : x ≤ 1 := hx.2.le
              have h1x_nn : 0 ≤ 1 - x := h1x.le
              have hx_nn : 0 ≤ x := hx.1.le
              have hp1_nn : 0 ≤ p + 1 := by linarith
              have hw_nn : 0 ≤ w := hw.1.le
              gcongr
          _ = a + (p + 1) + |p - 1| * w := by ring
      have h1wx_nn : 0 ≤ 1 - w * x := h1w_pos.le.trans h1wx_lo
      have h1x_nn : 0 ≤ 1 - x := h1x.le
      have hx_nn : 0 ≤ x := hx.1.le
      dsimp only [F', B]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx_nn _) (rpow_nonneg h1x_nn _))
          (rpow_nonneg h1wx_nn _))]
      calc x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ (p - 2) *
              |a * (1 - x) * (1 - w * x) - (p + 1) * x * (1 - w * x) - (p - 1) * w * x * (1 - x)|
          ≤ x ^ (a - 1) * (1 - x) ^ p * max ((1 - w) ^ (p - 2)) 1 * (a + (p + 1) + |p - 1| * w) := by gcongr
        _ = max ((1 - w) ^ (p - 2)) 1 * (a + (p + 1) + |p - 1| * w) * (x ^ (a - 1) * (1 - x) ^ p) := by ring
    have hftc : (∫ x in Ioo (0 : ℝ) 1, F' x) = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hF'_int) hF_t0 hF_t1,
        sub_self]
    -- Show integrability of each of the 3 terms in the ODE and combine!
    have hint_k : ∀ (k : ℕ) (r : ℝ),
        IntegrableOn (fun x : ℝ => x ^ (a - 1 + (k : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ r) (Ioo (0 : ℝ) 1) volume := by
      intro k r
      let B : ℝ := max ((1 - w) ^ r) (1 : ℝ)
      refine ((ekBase_int ha hp.le).const_mul B).mono'
        (by fun_prop : Measurable (fun x : ℝ => x ^ (a - 1 + (k : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ r)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
      have h1wx_lo : 1 - w ≤ 1 - w * x := by nlinarith [hw.1, hx.2]
      have h1wx_le1 : 1 - w * x ≤ 1 := by nlinarith [hw.1, hx.1]
      have hx_le : x ^ (a - 1 + (k : ℝ)) ≤ x ^ (a - 1) :=
        rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (le_add_of_nonneg_right (by positivity))
      have hrp_le : (1 - w * x) ^ r ≤ B := by
        rcases le_total 0 r with hr0 | hr0
        · exact ((rpow_le_rpow (h1w_pos.le.trans h1wx_lo) h1wx_le1 hr0).trans_eq (one_rpow _)).trans (le_max_right _ _)
        · exact (rpow_le_rpow_of_nonpos h1w_pos h1wx_lo hr0).trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
        (rpow_nonneg (h1w_pos.le.trans h1wx_lo) _)), mul_comm B]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hx_le (rpow_nonneg (sub_pos.mpr hx.2).le _)) hrp_le
        (rpow_nonneg (h1w_pos.le.trans h1wx_lo) _) (mul_nonneg (rpow_nonneg hx.1.le _) (rpow_nonneg (sub_pos.mpr hx.2).le _))
    have h0_int := hint_k 0 p
    have h1_int := hint_k 1 (p - 1)
    have h2_int := hint_k 2 (p - 2)
    have hcomb : w * (1 - w) * I2 w + ((a + p + 1) - (a - p + 1) * w) * I1 w + a * p * ekInt a p w =
        p * ∫ x in Ioo (0 : ℝ) 1, F' x := by
      dsimp only [I2, I1, ekInt]
      have hi2 : IntegrableOn (fun x => w * (1 - w) * (p * (p - 1) *
          (x ^ (a - 1 + ((2 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 2)))) (Ioo (0 : ℝ) 1) volume :=
        (h2_int.const_mul _).const_mul _
      have hi1 : IntegrableOn (fun x => (a + p + 1 - (a - p + 1) * w) * (-p *
          (x ^ (a - 1 + ((1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 1)))) (Ioo (0 : ℝ) 1) volume :=
        (h1_int.const_mul _).const_mul _
      have hi0 : IntegrableOn (fun x => a * p *
          (x ^ (a - 1) * (1 - x) ^ p * (1 - w * x) ^ p)) (Ioo (0 : ℝ) 1) volume := by
        unfold IntegrableOn
        simpa only [Nat.cast_zero, add_zero] using h0_int.const_mul (a * p)
      have hi21 : IntegrableOn (fun x => w * (1 - w) * (p * (p - 1) *
            (x ^ (a - 1 + ((2 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 2))) +
          (a + p + 1 - (a - p + 1) * w) * (-p *
            (x ^ (a - 1 + ((1 : ℕ) : ℝ)) * (1 - x) ^ p * (1 - w * x) ^ (p - 1)))) (Ioo (0 : ℝ) 1) volume :=
        hi2.add hi1
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add hi2 hi1, ← integral_add hi21 hi0]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have h1wx : 0 < 1 - w * x := by nlinarith [hw.1, hw.2, hx.1, hx.2]
      have hx1 : x ^ (a - 1 + ((1 : ℕ) : ℝ)) = x ^ (a - 1) * x := by
        rw [Nat.cast_one, rpow_add hx.1, rpow_one]
      have hx2 : x ^ (a - 1 + ((2 : ℕ) : ℝ)) = x ^ (a - 1) * x ^ 2 := by
        rw [Nat.cast_ofNat, rpow_add hx.1, rpow_two]
      have hw1 : (1 - w * x) ^ (p - 1) = (1 - w * x) ^ (p - 2) * (1 - w * x) := by
        rw [show p - 1 = (p - 2) + 1 by ring, rpow_add_one h1wx.ne']
      have hw0 : (1 - w * x) ^ p = (1 - w * x) ^ (p - 2) * (1 - w * x) ^ 2 := by
        rw [show p = (p - 1) + 1 by ring, rpow_add_one h1wx.ne', hw1]; ring
      dsimp only [F']
      rw [hx1, hx2, hw1, hw0]; ring
    rw [hcomb, hftc, mul_zero]
  refine ⟨?_, ?_, hE1, hE2, ?_⟩
  · dsimp only [E, ekInt, ekBeta]
    simp only [sq, zero_mul, sub_zero, one_rpow, mul_one]
    exact div_self hB.ne'
  · dsimp only [E']; simp
  · intro t ht
    have ht2 : t ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
    have hw := hode_w (t ^ 2) ht2
    dsimp only [E, E', E'']
    generalize I1 (t ^ 2) = v1 at hw ⊢
    generalize I2 (t ^ 2) = v2 at hw ⊢
    generalize ekInt a p (t ^ 2) = v0 at hw ⊢
    have hcancel : (((m : ℝ) + 1) / t + (2 * α - ((m : ℝ) + 2) - 3) * t) * (2 * t * v1 / ekBeta a p) =
        (2 * ((m : ℝ) + 1) + 2 * (2 * α - ((m : ℝ) + 2) - 3) * t ^ 2) * v1 / ekBeta a p := by
      field_simp [ht.1.ne', hB.ne']
    rw [hcancel]
    field_simp [hB.ne']
    dsimp only [a, p] at hw ⊢
    linear_combination 4 * hw

/-! ### Part 5C: Gronwall ODE Uniqueness & Exact Erdélyi–Kober Representation -/

private lemma ode_unique_zero (m : ℕ) {α R : ℝ} (hα2 : 2 ≤ α) (hαn : α < (m : ℝ) + 2)
    (hR0 : 0 < R) (hR1 : R < 1) {h h' h'' : ℝ → ℝ}
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt h (h' t) t)
    (hd2 : ∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt h' (h'' t) t)
    (hc' : ContinuousOn h' (Icc (0 : ℝ) R))
    (hode : ∀ t ∈ Ioo (0 : ℝ) R,
      (1 - t ^ 2) * h'' t + (((m : ℝ) + 1) / t + (2 * α - ((m : ℝ) + 2) - 3) * t) * h' t +
        (((m : ℝ) + 2) - α) * (α - 2) * h t = 0) :
    ∀ t ∈ Icc (0 : ℝ) R, h t = 0 := by
  let c₀ : ℝ := (((m : ℝ) + 2) - α) * (α - 2)
  have hc₀ : 0 ≤ c₀ := mul_nonneg (by linarith) (by linarith)
  let W : ℝ → ℝ := fun t => (1 - t ^ 2) * h' t ^ 2 + c₀ * h t ^ 2
  have h1R2 : 0 < 1 - R ^ 2 := by nlinarith
  let K : ℝ := 2 * |((m : ℝ) + 2) + 2 - 2 * α| * R / (1 - R ^ 2)
  have hK_nn : 0 ≤ K := by unfold K; positivity
  have hW_nn : ∀ t ∈ Icc (0 : ℝ) R, 0 ≤ W t := fun t ht =>
    add_nonneg (mul_nonneg (by nlinarith [ht.1, ht.2, hR1]) (sq_nonneg _)) (mul_nonneg hc₀ (sq_nonneg _))
  have hW0 : W 0 = 0 := by simp [W, hh0, hh'0]
  have hW_cont : ContinuousOn W (Icc (0 : ℝ) R) := by
    have hc : ContinuousOn h (Icc (0 : ℝ) R) := fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
    exact ((continuousOn_const.sub (continuousOn_id.pow 2)).mul (hc'.pow 2)).add
      (continuousOn_const.mul (hc.pow 2))
  have hW_deriv : ∀ t ∈ Ioo (0 : ℝ) R,
      HasDerivAt W ((-2 * ((m : ℝ) + 1) / t + 2 * (((m : ℝ) + 2) + 2 - 2 * α) * t) * h' t ^ 2) t := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) R := ⟨ht.1.le, ht.2.le⟩
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => h' s ^ 2) (2 * h' t * h'' t) t := by
      refine ((hd2 t ht).pow 2).congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun s : ℝ => h s ^ 2) (2 * h t * h' t) t := by
      refine ((hd1 t ht_icc).pow 2).congr_deriv ?_
      simp
    refine ((h1.mul h2).add (h3.const_mul c₀)).congr_deriv ?_
    have ho := hode t ht
    dsimp only [c₀]
    linear_combination (2 * h' t) * ho
  have hG_anti : AntitoneOn (fun t => Real.exp (-K * t) * W t) (Icc (0 : ℝ) R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hW_cont)
      (fun t ht => by
        rw [interior_Icc] at ht
        have he : HasDerivAt (fun s : ℝ => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
          refine (((hasDerivAt_id' t).const_mul (-K)).exp).congr_deriv ?_; ring
        exact (he.mul (hW_deriv t ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
      refine (((hasDerivAt_id' t).const_mul (-K)).exp).congr_deriv ?_; ring
    change deriv ((fun s => Real.exp (-K * s)) * W) t ≤ 0
    rw [(he.mul (hW_deriv t ht)).deriv]
    have h1t2 : 1 - R ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hW_ge : (1 - R ^ 2) * h' t ^ 2 ≤ W t := by
      dsimp only [W]
      have h1 : (1 - R ^ 2) * h' t ^ 2 ≤ (1 - t ^ 2) * h' t ^ 2 :=
        mul_le_mul_of_nonneg_right h1t2 (sq_nonneg _)
      have h2 : 0 ≤ c₀ * h t ^ 2 := mul_nonneg hc₀ (sq_nonneg _)
      linarith
    have hlin_bd : (-2 * ((m : ℝ) + 1) / t + 2 * (((m : ℝ) + 2) + 2 - 2 * α) * t) * h' t ^ 2 ≤ K * W t := by
      have hneg : -2 * ((m : ℝ) + 1) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) ht.1.le
      have hpos_t : 2 * (((m : ℝ) + 2) + 2 - 2 * α) * t ≤ 2 * |((m : ℝ) + 2) + 2 - 2 * α| * R := by
        have ht0 : 0 ≤ t := ht.1.le
        calc 2 * (((m : ℝ) + 2) + 2 - 2 * α) * t
            ≤ 2 * |((m : ℝ) + 2) + 2 - 2 * α| * t := by gcongr; exact le_abs_self _
          _ ≤ 2 * |((m : ℝ) + 2) + 2 - 2 * α| * R := by gcongr; exact ht.2.le
      have hKW : 2 * |((m : ℝ) + 2) + 2 - 2 * α| * R * h' t ^ 2 ≤ K * W t := by
        have : 2 * |((m : ℝ) + 2) + 2 - 2 * α| * R * h' t ^ 2 = K * ((1 - R ^ 2) * h' t ^ 2) := by
          unfold K; field_simp [h1R2.ne']
        rw [this]
        exact mul_le_mul_of_nonneg_left hW_ge hK_nn
      calc (-2 * ((m : ℝ) + 1) / t + 2 * (((m : ℝ) + 2) + 2 - 2 * α) * t) * h' t ^ 2
          ≤ (2 * |((m : ℝ) + 2) + 2 - 2 * α| * R) * h' t ^ 2 := by
            refine mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ K * W t := hKW
    have hexp_pos : 0 < Real.exp (-K * t) := Real.exp_pos _
    nlinarith
  have hW_zero : ∀ t ∈ Icc (0 : ℝ) R, W t = 0 := fun t ht => by
    have hle := hG_anti (left_mem_Icc.mpr hR0.le) ht ht.1
    dsimp only at hle
    rw [hW0, mul_zero] at hle
    have hle0 : W t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
    exact le_antisymm hle0 (hW_nn t ht)
  have hh'_zero : ∀ t ∈ Icc (0 : ℝ) R, h' t = 0 := fun t ht => by
    have h0 := hW_zero t ht
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hR1]
    have hsq0 : (1 - t ^ 2) * h' t ^ 2 = 0 := by
      dsimp only [W] at h0
      nlinarith [mul_nonneg hc₀ (sq_nonneg (h t)), mul_nonneg h1t2.le (sq_nonneg (h' t))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left h1t2.ne')
  intro t ht
  have hcont : ContinuousOn h (Icc (0 : ℝ) t) := fun s hs =>
    (hd1 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn h (Icc (0 : ℝ) t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun s hs => (hd1 s ⟨(interior_subset hs : s ∈ Icc 0 t).1,
        (interior_subset hs : s ∈ Icc 0 t).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Icc 0 R := ⟨(interior_subset hs : s ∈ Icc 0 t).1, (interior_subset hs : s ∈ Icc 0 t).2.trans ht.2⟩
        rw [(hd1 s hs').deriv, hh'_zero s hs'])
  have hanti : AntitoneOn h (Icc (0 : ℝ) t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont
      (fun s hs => (hd1 s ⟨(interior_subset hs : s ∈ Icc 0 t).1,
        (interior_subset hs : s ∈ Icc 0 t).2.trans ht.2⟩).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' : s ∈ Icc 0 R := ⟨(interior_subset hs : s ∈ Icc 0 t).1, (interior_subset hs : s ∈ Icc 0 t).2.trans ht.2⟩
        rw [(hd1 s hs').deriv, hh'_zero s hs'])
  exact le_antisymm (hh0 ▸ hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)
    (hh0 ▸ hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1)

/-- **Exact Erdélyi–Kober factorization of the spherical mean for all `2 ≤ α < m + 2`:** -/
private lemma meanAngle_eq_ek (m : ℕ) {α : ℝ} (hα2 : 2 ≤ α) (hαn : α < (m : ℝ) + 2)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    Riesz.meanAngle m ((α - ((m : ℝ) + 2)) / 2) u / Riesz.meanAngle m 0 0 =
      ekInt (((m : ℝ) + 2 - α) / 2) (α / 2 - 1) (u ^ 2) /
        ekBeta (((m : ℝ) + 2 - α) / 2) (α / 2 - 1) := by
  rcases hα2.eq_or_lt with rfl | hα2_lt
  · have hM0 : 0 < Riesz.meanAngle m 0 0 := Riesz.meanAngle_pos m 0 (by norm_num)
    have hq : ((2 : ℝ) - ((m : ℝ) + 2)) / 2 = -(m : ℝ) / 2 := by ring
    have hp : (2 : ℝ) / 2 - 1 = 0 := by ring
    have ha : 0 < (((m : ℝ) + 2) - 2) / 2 := by linarith
    have hB : 0 < ekBeta ((((m : ℝ) + 2) - 2) / 2) 0 := ekBeta_pos ha le_rfl
    rw [hq, meanAngle_eq_const_of_two m hu, div_self hM0.ne', hp]
    have hek : ekInt ((((m : ℝ) + 2) - 2) / 2) 0 (u ^ 2) = ekBeta ((((m : ℝ) + 2) - 2) / 2) 0 := by
      unfold ekInt ekBeta; simp
    rw [hek, div_self hB.ne']
  · obtain ⟨hf0, hf'0, hf1, hf2, hfode⟩ := meanAngle_ode m α
    obtain ⟨hE0, hE'0, hE1, hE2, hEode⟩ := ek_ode m hα2_lt hαn
    let R : ℝ := (u + 1) / 2
    have hR0 : 0 < R := by dsimp only [R]; linarith [hu.1]
    have hR1 : R < 1 := by dsimp only [R]; linarith [hu.2]
    have hu_mem : u ∈ Icc (0 : ℝ) R := ⟨hu.1, by dsimp only [R]; linarith [hu.2]⟩
    have hsub := ode_unique_zero m hα2 hαn hR0 hR1
      (h := fun t => Riesz.meanAngle m ((α - ((m : ℝ) + 2)) / 2) t / Riesz.meanAngle m 0 0 -
        ekInt (((m : ℝ) + 2 - α) / 2) (α / 2 - 1) (t ^ 2) / ekBeta (((m : ℝ) + 2 - α) / 2) (α / 2 - 1))
      (by linarith [hf0, hE0]) (by linarith [hf'0, hE'0])
      (fun t ht => (hf1 t ⟨by linarith [ht.1], ht.2.trans_lt hR1⟩).sub
        (hE1 t ⟨by linarith [ht.1], ht.2.trans_lt hR1⟩))
      (fun t ht => (hf2 t ⟨by linarith [ht.1], ht.2.trans hR1⟩).sub
        (hE2 t ⟨by linarith [ht.1], ht.2.trans hR1⟩))
      (fun t ht => ((hf2 t ⟨by linarith [ht.1], ht.2.trans_lt hR1⟩).sub
        (hE2 t ⟨by linarith [ht.1], ht.2.trans_lt hR1⟩)).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hR1⟩
        have h1 := hfode t ht01
        have h2 := hEode t ht01
        linear_combination h1 - h2)
      u hu_mem
    exact sub_eq_zero.mp hsub

/-! ### Part 5D: One-Sided Erdélyi–Kober Factors and Convolution `TP₂` / `OverlapStrict` -/

/-- One-sided Erdélyi–Kober factor `φ_{c, p}(v) = e^{-cv}(1 - e^{-2v})^p 1_{v > 0}`. -/
private def ekFactor (c p v : ℝ) : ℝ :=
  if 0 < v then Real.exp (-c * v) * (1 - Real.exp (-2 * v)) ^ p else 0

private lemma ekFactor_nonneg {c p : ℝ} (v : ℝ) : 0 ≤ ekFactor c p v := by
  unfold ekFactor
  split_ifs with hv
  · have h1 : 0 < 1 - Real.exp (-2 * v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    exact mul_nonneg (Real.exp_pos _).le (rpow_nonneg h1.le _)
  · exact le_rfl

private lemma ekFactor_pos {c p v : ℝ} (hv : 0 < v) : 0 < ekFactor c p v := by
  unfold ekFactor
  simp only [hv, ↓reduceIte]
  have h1 : 0 < 1 - Real.exp (-2 * v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact mul_pos (Real.exp_pos _) (rpow_pos_of_pos h1 _)

private lemma ekFactor_measurable (c p : ℝ) : Measurable (ekFactor c p) := by
  unfold ekFactor
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

private lemma ekFactor_integrable {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    Integrable (ekFactor c p) volume := by
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-c * v)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : Integrable ((Ioi (0 : ℝ)).indicator (fun v => Real.exp (-c * v))) volume :=
    IntegrableOn.integrable_indicator h1 measurableSet_Ioi
  refine h2.mono' (ekFactor_measurable c p).aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (ekFactor_nonneg v)]
  unfold ekFactor
  by_cases hv : 0 < v
  · simp only [hv, ↓reduceIte]
    rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from hv)]
    have hlt1 : 1 - Real.exp (-2 * v) ≤ 1 := by linarith [Real.exp_pos (-2 * v)]
    have hpos1 : 0 < 1 - Real.exp (-2 * v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hpow : (1 - Real.exp (-2 * v)) ^ p ≤ 1 :=
      (rpow_le_rpow hpos1.le hlt1 hp).trans_eq (one_rpow p)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hpow
  · simp only [hv, ↓reduceIte]
    rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv)]

/-- Exact `2 × 2` minor positivity of `ekFactor c p` for `p > 0`:
nonnegative everywhere for `x < t, z₁ < z₂`, and strictly positive whenever `t < z₁`! -/
private lemma ekFactor_minor {c p : ℝ} (hp : 0 < p) {x t z₁ z₂ : ℝ} (hxt : x < t) (hz : z₁ < z₂) :
    0 ≤ ekFactor c p (z₁ - x) * ekFactor c p (z₂ - t) - ekFactor c p (z₁ - t) * ekFactor c p (z₂ - x) ∧
    (t < z₁ → 0 < ekFactor c p (z₁ - x) * ekFactor c p (z₂ - t) - ekFactor c p (z₁ - t) * ekFactor c p (z₂ - x)) := by
  by_cases ht1 : 0 < z₁ - t
  · have h1 : 0 < z₁ - x := by linarith
    have h2 : 0 < z₂ - t := by linarith
    have h3 : 0 < z₂ - x := by linarith
    have hpos_strict : 0 < ekFactor c p (z₁ - x) * ekFactor c p (z₂ - t) -
        ekFactor c p (z₁ - t) * ekFactor c p (z₂ - x) := by
      unfold ekFactor
      simp only [h1, h2, ht1, h3, ↓reduceIte]
      have hexp_eq : Real.exp (-c * (z₁ - x)) * Real.exp (-c * (z₂ - t)) =
          Real.exp (-c * (z₁ - t)) * Real.exp (-c * (z₂ - x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have he_pos : 0 < Real.exp (-c * (z₁ - x)) * Real.exp (-c * (z₂ - t)) :=
        mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have ha1 : 0 < 1 - Real.exp (-2 * (z₁ - x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have ha2 : 0 < 1 - Real.exp (-2 * (z₂ - t)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hb1 : 0 < 1 - Real.exp (-2 * (z₁ - t)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hb2 : 0 < 1 - Real.exp (-2 * (z₂ - x)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hcross : (1 - Real.exp (-2 * (z₁ - t))) * (1 - Real.exp (-2 * (z₂ - x))) <
          (1 - Real.exp (-2 * (z₁ - x))) * (1 - Real.exp (-2 * (z₂ - t))) := by
        have hid : (1 - Real.exp (-2 * (z₁ - x))) * (1 - Real.exp (-2 * (z₂ - t))) -
            (1 - Real.exp (-2 * (z₁ - t))) * (1 - Real.exp (-2 * (z₂ - x))) =
            (Real.exp (-2 * z₁) - Real.exp (-2 * z₂)) * (Real.exp (2 * t) - Real.exp (2 * x)) := by
          have e1 : Real.exp (-2 * (z₁ - x)) = Real.exp (-2 * z₁) * Real.exp (2 * x) := by
            rw [← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (-2 * (z₂ - t)) = Real.exp (-2 * z₂) * Real.exp (2 * t) := by
            rw [← Real.exp_add]; congr 1; ring
          have e3 : Real.exp (-2 * (z₁ - t)) = Real.exp (-2 * z₁) * Real.exp (2 * t) := by
            rw [← Real.exp_add]; congr 1; ring
          have e4 : Real.exp (-2 * (z₂ - x)) = Real.exp (-2 * z₂) * Real.exp (2 * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [e1, e2, e3, e4]; ring
        have hpos : 0 < (Real.exp (-2 * z₁) - Real.exp (-2 * z₂)) * (Real.exp (2 * t) - Real.exp (2 * x)) :=
          mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
            (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
        linarith
      have hpow_lt : (1 - Real.exp (-2 * (z₁ - t))) ^ p * (1 - Real.exp (-2 * (z₂ - x))) ^ p <
          (1 - Real.exp (-2 * (z₁ - x))) ^ p * (1 - Real.exp (-2 * (z₂ - t))) ^ p := by
        rw [← mul_rpow hb1.le hb2.le, ← mul_rpow ha1.le ha2.le]
        exact rpow_lt_rpow (mul_pos hb1 hb2).le hcross hp
      calc 0 < (Real.exp (-c * (z₁ - x)) * Real.exp (-c * (z₂ - t))) *
            ((1 - Real.exp (-2 * (z₁ - x))) ^ p * (1 - Real.exp (-2 * (z₂ - t))) ^ p -
             (1 - Real.exp (-2 * (z₁ - t))) ^ p * (1 - Real.exp (-2 * (z₂ - x))) ^ p) :=
            mul_pos he_pos (sub_pos.mpr hpow_lt)
        _ = Real.exp (-c * (z₁ - x)) * (1 - Real.exp (-2 * (z₁ - x))) ^ p *
              (Real.exp (-c * (z₂ - t)) * (1 - Real.exp (-2 * (z₂ - t))) ^ p) -
            Real.exp (-c * (z₁ - t)) * (1 - Real.exp (-2 * (z₁ - t))) ^ p *
              (Real.exp (-c * (z₂ - x)) * (1 - Real.exp (-2 * (z₂ - x))) ^ p) := by
            linear_combination -((1 - Real.exp (-2 * (z₁ - t))) ^ p * (1 - Real.exp (-2 * (z₂ - x))) ^ p) * hexp_eq
    exact ⟨hpos_strict.le, fun _ => hpos_strict⟩
  · have hzero : ekFactor c p (z₁ - t) = 0 := by unfold ekFactor; simp only [ht1, ↓reduceIte]
    rw [hzero, zero_mul, sub_zero]
    exact ⟨mul_nonneg (ekFactor_nonneg _) (ekFactor_nonneg _), fun h => absurd (sub_pos.mpr h) ht1⟩

/-- Change of variables `x = exp (-2 * τ)` expressing the convolution of `ekFactor A p` and `ekFactor B p`
in terms of `ekInt ((A + B) / 2) p`. -/
private lemma ekFactor_conv_eq {A B p : ℝ} (_hA : 0 < A) (_hB : 0 < B) (_hp : 0 ≤ p) (t s : ℝ) :
    (∫ z : ℝ, ekFactor A p (z - t) * ekFactor B p (z - s)) =
      (1 / 2 : ℝ) * Real.exp (-B * max (t - s) 0 - A * max (-(t - s)) 0) *
        ekInt ((A + B) / 2) p (Real.exp (-2 * |t - s|)) := by
  let m := max t s
  have hsupp : ∀ z : ℝ, ekFactor A p (z - t) * ekFactor B p (z - s) =
      (Ioi m).indicator (fun z => Real.exp (-A * (z - t) - B * (z - s)) *
        (1 - Real.exp (-2 * (z - t))) ^ p * (1 - Real.exp (-2 * (z - s))) ^ p) z := fun z => by
    unfold ekFactor
    by_cases hm : m < z
    · have hzt : 0 < z - t := by have := le_max_left t s; linarith
      have hzs : 0 < z - s := by have := le_max_right t s; linarith
      simp only [hzt, hzs, ↓reduceIte]
      rw [indicator_of_mem (show z ∈ Ioi m from hm),
        show -A * (z - t) - B * (z - s) = -A * (z - t) + -B * (z - s) by ring, Real.exp_add]
      ring
    · rw [indicator_of_notMem (show z ∉ Ioi m from hm)]
      have hle : z ≤ t ∨ z ≤ s := le_max_iff.mp (not_lt.mp hm)
      rcases hle with h | h
      · have hnt : ¬ 0 < z - t := by linarith
        simp only [hnt, ↓reduceIte, zero_mul]
      · have hns : ¬ 0 < z - s := by linarith
        simp only [hns, ↓reduceIte, mul_zero]
  simp_rw [hsupp]
  rw [integral_indicator measurableSet_Ioi]
  -- Shift `z = m + τ` (`τ ∈ Ioi 0`)
  have hshift : (∫ z in Ioi m, Real.exp (-A * (z - t) - B * (z - s)) *
      (1 - Real.exp (-2 * (z - t))) ^ p * (1 - Real.exp (-2 * (z - s))) ^ p) =
      ∫ τ in Ioi (0 : ℝ), Real.exp (-A * (m - t) - B * (m - s)) * Real.exp (-(A + B) * τ) *
        (1 - Real.exp (-2 * (m - t)) * Real.exp (-2 * τ)) ^ p *
        (1 - Real.exp (-2 * (m - s)) * Real.exp (-2 * τ)) ^ p := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := fun τ => τ + m) (f' := fun _ => 1)
      measurableSet_Ioi (fun τ _ => ((hasDerivAt_id' τ).add_const m).hasDerivWithinAt)
      (fun τ₁ _ τ₂ _ heq => add_right_cancel heq)
      (fun z => Real.exp (-A * (z - t) - B * (z - s)) *
        (1 - Real.exp (-2 * (z - t))) ^ p * (1 - Real.exp (-2 * (z - s))) ^ p)
    have himg : (fun τ => τ + m) '' Ioi (0 : ℝ) = Ioi m := by
      ext z; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨τ, hτ, hEq⟩ => by linarith, fun hz => ⟨z - m, by linarith, by ring⟩⟩
    rw [himg] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [abs_one, one_smul]
    have e1 : Real.exp (-A * (τ + m - t) - B * (τ + m - s)) =
        Real.exp (-A * (m - t) - B * (m - s)) * Real.exp (-(A + B) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-2 * (τ + m - t)) = Real.exp (-2 * (m - t)) * Real.exp (-2 * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-2 * (τ + m - s)) = Real.exp (-2 * (m - s)) * Real.exp (-2 * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3]
  rw [hshift]
  -- Simplify `m - t` and `m - s`: one is `0` and the other is `|t - s|`!
  have hpre : -A * (m - t) - B * (m - s) = -B * max (t - s) 0 - A * max (-(t - s)) 0 := by
    dsimp only [m]
    rcases le_total t s with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith)]; ring
  have hprod_eq : ∀ τ : ℝ,
      (1 - Real.exp (-2 * (m - t)) * Real.exp (-2 * τ)) ^ p *
        (1 - Real.exp (-2 * (m - s)) * Real.exp (-2 * τ)) ^ p =
      (1 - Real.exp (-2 * τ)) ^ p * (1 - Real.exp (-2 * |t - s|) * Real.exp (-2 * τ)) ^ p := fun τ => by
    dsimp only [m]
    rcases le_total t s with h | h
    · rw [max_eq_right h, sub_self, mul_zero, Real.exp_zero, one_mul, abs_of_nonpos (sub_nonpos.mpr h),
        show -(t - s) = s - t by ring, mul_comm]
    · rw [max_eq_left h, sub_self, mul_zero, Real.exp_zero, one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
  simp_rw [hpre, mul_assoc, hprod_eq]
  rw [integral_const_mul]
  -- Substitute `x = Real.exp (-2 * τ)` (`τ ∈ Ioi 0` ↔ `x ∈ Ioo 0 1`)!
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun τ => Real.exp (-2 * τ)) (f' := fun τ => -2 * Real.exp (-2 * τ))
    measurableSet_Ioi
    (fun τ _ => by
      have h := ((hasDerivAt_id' τ).const_mul (-2 : ℝ)).exp
      exact (by convert h using 1; ring : HasDerivAt (fun τ => Real.exp (-2 * τ)) (-2 * Real.exp (-2 * τ)) τ).hasDerivWithinAt)
    (fun τ₁ _ τ₂ _ heq => by
      have := Real.exp_injective heq; linarith)
    (fun x => x ^ ((A + B) / 2 - 1) * (1 - x) ^ p * (1 - Real.exp (-2 * |t - s|) * x) ^ p)
  have himg : (fun τ => Real.exp (-2 * τ)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-Real.log x / 2, by have := Real.log_neg hx0 hx1; linarith, ?_⟩
      rw [show -2 * (-Real.log x / 2) = Real.log x by ring, Real.exp_log hx0]
  rw [himg] at hsub
  have heq_ek : ekInt ((A + B) / 2) p (Real.exp (-2 * |t - s|)) =
      2 * ∫ τ in Ioi (0 : ℝ), Real.exp (-(A + B) * τ) *
        ((1 - Real.exp (-2 * τ)) ^ p * (1 - Real.exp (-2 * |t - s|) * Real.exp (-2 * τ)) ^ p) := by
    unfold ekInt
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _)]
    have hexp_pow : Real.exp (-2 * τ) * Real.exp (-2 * τ) ^ ((A + B) / 2 - 1) = Real.exp (-(A + B) * τ) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    linear_combination (2 * (1 - Real.exp (-2 * τ)) ^ p * (1 - Real.exp (-2 * |t - s|) * Real.exp (-2 * τ)) ^ p) * hexp_pow
  rw [heq_ek]; ring

namespace CenteredSolution

variable {E : Exponents n} (S : CenteredSolution E)

/-- For `2 ≤ E.α`, the cylindrical kernel `S.G (t - s)` has the exact Erdélyi–Kober
convolution factorization for ALL `t, s : ℝ` (including the diagonal `t = s`). -/
lemma G_eq_ek_conv (hα2 : 2 ≤ E.α) :
    ∃ C_G > (0 : ℝ), ∀ t s : ℝ,
      S.G (t - s) = C_G * ∫ z : ℝ,
        ekFactor (E.a - E.β) (E.α / 2 - 1) (z - t) *
          ekFactor (E.b - E.γ) (E.α / 2 - 1) (z - s) := by
  have hn3 : 3 ≤ n := by
    have hlt : (2 : ℝ) < n := hα2.trans_lt E.admissible.subdim
    have h2n : 2 < n := by exact_mod_cast hlt
    omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hαn : E.α < (m : ℝ) + 2 := by simpa [Nat.cast_add] using E.admissible.subdim
  have hl_eq : S.l = ((m : ℝ) + 2) - E.α := by unfold l; push_cast; ring
  have hA : 0 < E.a - E.β := S.ids.A_pos
  have hB : 0 < E.b - E.γ := S.ids.B_pos
  have hAB : (E.a - E.β) + (E.b - E.γ) = S.l := S.ids.sumAB
  have hp : 0 ≤ E.α / 2 - 1 := by linarith
  have ha : 0 < (((m : ℝ) + 2) - E.α) / 2 := by linarith
  have hAB2 : ((E.a - E.β) + (E.b - E.γ)) / 2 = (((m : ℝ) + 2) - E.α) / 2 := by rw [hAB, hl_eq]
  let c₀ : ℝ := (SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0
  have hc₀ : 0 < c₀ := mul_pos (SecantSpectrum.surface_pos (Nat.succ_pos m))
    (Riesz.meanAngle_pos m 0 (by norm_num))
  have hB_pos : 0 < ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) := ekBeta_pos ha hp
  let C_G : ℝ := 2 * c₀ / ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1)
  have hCG_pos : 0 < C_G := by unfold C_G; positivity
  -- First establish the formula for ALL `t ≠ s` via `G_eq_haar` + `SecantSpectrum.haar_polar` + `meanAngle_eq_ek`!
  have hne : ∀ t s : ℝ, t ≠ s →
      S.G (t - s) = c₀ * Real.exp (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) *
        (ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) (Real.exp (-2 * |t - s|)) /
          ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1)) := by
    intro t s hts
    rw [← S.G_eq_haar t s]
    have hmean_ts : (SecantSpectrum.haarKernel S.pole S.l).K (Real.exp t) (Real.exp s) =
        c₀ * Real.exp (-S.l * max t s) *
          (Riesz.meanAngle m ((E.α - ((m : ℝ) + 2)) / 2) (Real.exp (-|t - s|)) / Riesz.meanAngle m 0 0) := by
      rcases lt_or_gt_of_ne hts with hlt | hgt
      · have hexp_lt : Real.exp t < Real.exp s := Real.exp_lt_exp.mpr hlt
        rw [show S.pole = SecantSpectrum.pole m from rfl, hl_eq,
          SecantSpectrum.haar_polar m E.α (Real.exp_pos t) hexp_lt]
        unfold Riesz.angular c₀
        rw [← Real.exp_sub, max_eq_right hlt.le, abs_of_nonpos (sub_nonpos.mpr hlt.le), neg_neg,
          ← hl_eq, ← Real.exp_mul]
        have h1 : E.α - ((m : ℝ) + 2) = -S.l := by linarith [hl_eq]
        rw [h1, show -S.l * s = s * -S.l by ring]; ring
      · rw [SecantSpectrum.haar_symm S.pole_norm S.l (Real.exp t) (Real.exp s)]
        have hexp_lt : Real.exp s < Real.exp t := Real.exp_lt_exp.mpr hgt
        rw [show S.pole = SecantSpectrum.pole m from rfl, hl_eq,
          SecantSpectrum.haar_polar m E.α (Real.exp_pos s) hexp_lt]
        unfold Riesz.angular c₀
        rw [← Real.exp_sub, max_eq_left hgt.le, abs_of_nonneg (sub_nonneg.mpr hgt.le),
          show -(t - s) = s - t by ring, ← hl_eq, ← Real.exp_mul]
        have h1 : E.α - ((m : ℝ) + 2) = -S.l := by linarith [hl_eq]
        rw [h1, show -S.l * t = t * -S.l by ring]; ring
    rw [hmean_ts]
    have hu : Real.exp (-|t - s|) ∈ Ico (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr (sub_ne_zero.mpr hts)))⟩
    rw [meanAngle_eq_ek m hα2 hαn hu,
      show Real.exp (-|t - s|) ^ 2 = Real.exp (-2 * |t - s|) by rw [sq, ← Real.exp_add]; congr 1; ring]
    have hexp_comb : Real.exp ((E.a - E.β) * t) * Real.exp (-S.l * max t s) * Real.exp ((E.b - E.γ) * s) =
        Real.exp (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rcases le_total t s with h | h
      · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith)]
        linear_combination s * hAB
      · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith)]
        linear_combination t * hAB
    linear_combination (c₀ * (ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) (Real.exp (-2 * |t - s|)) /
      ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1))) * hexp_comb
  -- Diagonal value `S.G 0`: pass `u ↑ 1` via `SecantSpectrum.zonal_integral` + DCT on `Ioo 0 π` and `Ioo 0 1`!
  have hG0 : S.G 0 = c₀ * (ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) 1 /
      ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1)) := by
    let q : ℝ := (E.α - ((m : ℝ) + 2)) / 2
    have hq_eq : 2 * q = -S.l := by dsimp only [q]; linarith [hl_eq]
    have hM0 : 0 < Riesz.meanAngle m 0 0 := Riesz.meanAngle_pos m 0 (by norm_num)
    -- Step 1: `S.G 0 = (surface (m+1)).real univ * ∫ θ in Ioo 0 π, Riesz.shell m q 1 θ` via `zonal_integral`!
    have hG0_shell : S.G 0 = (SecantSpectrum.surface (m + 1)).real univ *
        ∫ θ in Ioo 0 Real.pi, Riesz.shell m q 1 θ := by
      have hG0_def : S.G 0 = ∫ θ : SecantSpectrum.Directions (m + 2),
          (2 - 2 * ⟪SecantSpectrum.pole m, (θ : Space (m + 2))⟫_ℝ) ^ q ∂SecantSpectrum.surface (m + 2) := by
        unfold G MovingPlanes.sphericalLag MovingPlanes.angularMass
        simp only [neg_zero, max_self, mul_zero, sub_zero, Real.exp_zero, one_mul, abs_zero, one_smul]
        refine integral_congr_ae (.of_forall fun θ => ?_)
        have hθ : ‖(θ : Space (m + 2))‖ = 1 := by simp
        have hpole_eq : S.pole = SecantSpectrum.pole m := rfl
        have hsq : ‖S.pole - (θ : Space (m + 2))‖ ^ 2 =
            2 - 2 * ⟪SecantSpectrum.pole m, (θ : Space (m + 2))⟫_ℝ := by
          rw [norm_sub_sq_real, S.pole_norm, hθ, hpole_eq]; ring
        have hnn : 0 ≤ 2 - 2 * ⟪SecantSpectrum.pole m, (θ : Space (m + 2))⟫_ℝ := hsq ▸ sq_nonneg _
        dsimp only
        rw [← Real.sqrt_sq (norm_nonneg (S.pole - (θ : Space (m + 2)))), hsq,
          Real.sqrt_eq_rpow, ← rpow_mul hnn]
        congr 1; linarith [hq_eq]
      rw [hG0_def]
      let f : ℝ → ℝ := fun u => (2 - 2 * u) ^ q
      have hm_f : Measurable f := by unfold f; fun_prop
      have hg_meas : Measurable (fun θ : SecantSpectrum.Directions (m + 2) =>
          f ⟪SecantSpectrum.pole m, (θ : Space (m + 2))⟫_ℝ) :=
        hm_f.comp (continuous_const.inner continuous_subtype_val).measurable
      have hn : 0 ≤ᵐ[SecantSpectrum.surface (m + 2)] fun θ => f ⟪SecantSpectrum.pole m, (θ : Space (m + 2))⟫_ℝ :=
        .of_forall fun θ => rpow_nonneg (by
          have hcs := real_inner_le_norm (SecantSpectrum.pole m) (θ : Space (m + 2))
          rw [SecantSpectrum.pole_unit m, show ‖(θ : Space (m + 2))‖ = 1 by simp, mul_one] at hcs
          linarith) _
      rw [integral_eq_lintegral_of_nonneg_ae hn hg_meas.aestronglyMeasurable,
        SecantSpectrum.zonal_integral m hm_f.ennreal_ofReal, ENNReal.toReal_mul, ← Measure.real_def]
      congr 1
      have hsh_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 Real.pi)] Riesz.shell m q 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact mul_nonneg (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le m)
          (rpow_nonneg (by have := Real.cos_le_one θ; unfold Riesz.chord; linarith) _)
      have hsh_meas : Measurable (Riesz.shell m q 1) := by unfold Riesz.shell Riesz.chord; fun_prop
      rw [integral_eq_lintegral_of_nonneg_ae hsh_nn hsh_meas.aestronglyMeasurable]
      congr 1
      unfold SecantSpectrum.angleMass
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le m)]
      congr 1; unfold Riesz.shell Riesz.chord f; ring
    -- Step 2: Uniform constant bound on `Riesz.shell m q u θ` for `u ∈ [1/2, 1]` and `θ ∈ (0, π)`!
    have hshell_dom : ∀ u ∈ Icc (1 / 2 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        0 ≤ Riesz.shell m q u θ ∧ Riesz.shell m q u θ ≤ (2 : ℝ) ^ ((m : ℝ) + q) := fun u hu θ hθ => by
      have hsin_half : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      have hsin_half_le : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
      have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
      have hchord_id : Riesz.chord u θ = (1 - u) ^ 2 + 4 * u * Real.sin (θ / 2) ^ 2 := by
        unfold Riesz.chord
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          rw [mul_div_cancel₀ _ two_ne_zero] at this
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        rw [hcos]; ring
      have hchord_ge : 2 * Real.sin (θ / 2) ^ 2 ≤ Riesz.chord u θ := by
        rw [hchord_id]; nlinarith [sq_nonneg (1 - u), sq_nonneg (Real.sin (θ / 2)), hu.1]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hchord_pos : 0 < Riesz.chord u θ := (by positivity : 0 < 2 * Real.sin (θ / 2) ^ 2).trans_le hchord_ge
      refine ⟨mul_nonneg (pow_nonneg hsin_pos.le m) (rpow_nonneg hchord_pos.le _), ?_⟩
      have hq_neg : q ≤ 0 := by dsimp only [q]; linarith
      have h1 : Real.sin θ ^ m ≤ (2 * Real.sin (θ / 2)) ^ m := by
        refine pow_le_pow_left₀ hsin_pos.le ?_ m
        rw [hsin_eq]
        have hcos_le : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
        nlinarith
      have h2 : Riesz.chord u θ ^ q ≤ (2 * Real.sin (θ / 2) ^ 2) ^ q :=
        rpow_le_rpow_of_nonpos (by positivity) hchord_ge hq_neg
      have h3 : (2 * Real.sin (θ / 2)) ^ m * (2 * Real.sin (θ / 2) ^ 2) ^ q =
          (2 : ℝ) ^ ((m : ℝ) + q) * Real.sin (θ / 2) ^ (E.α - 2) := by
        rw [mul_pow, ← rpow_natCast 2 m, ← rpow_natCast (Real.sin (θ / 2)) m,
          mul_rpow (by norm_num) (sq_nonneg _), ← rpow_natCast (Real.sin (θ / 2)) 2,
          ← rpow_mul hsin_half.le]
        have he1 : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ ((m : ℝ) + q) := (rpow_add two_pos _ _).symm
        have he2 : Real.sin (θ / 2) ^ (m : ℝ) * Real.sin (θ / 2) ^ ((2 : ℕ) * q) =
            Real.sin (θ / 2) ^ (E.α - 2) := by
          rw [← rpow_add hsin_half]; congr 1; push_cast; dsimp only [q]; ring
        linear_combination (Real.sin (θ / 2) ^ (m : ℝ) * Real.sin (θ / 2) ^ ((2 : ℕ) * q)) * he1 +
          ((2 : ℝ) ^ ((m : ℝ) + q)) * he2
      have h4 : Real.sin (θ / 2) ^ (E.α - 2) ≤ 1 :=
        (rpow_le_rpow hsin_half.le hsin_half_le (by linarith)).trans_eq (one_rpow _)
      calc Riesz.shell m q u θ = Real.sin θ ^ m * Riesz.chord u θ ^ q := rfl
        _ ≤ (2 * Real.sin (θ / 2)) ^ m * (2 * Real.sin (θ / 2) ^ 2) ^ q :=
            mul_le_mul h1 h2 (rpow_nonneg hchord_pos.le _) (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) + q) * Real.sin (θ / 2) ^ (E.α - 2) := h3
        _ ≤ (2 : ℝ) ^ ((m : ℝ) + q) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) + q) := mul_one _
    -- Step 3: DCT along `u_k = 1 - 1 / (k + 2)` on both `meanAngle` and `ekInt`!
    let uk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have huk_mem : ∀ k, uk k ∈ Icc (1 / 2 : ℝ) 1 := fun k => by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      exact ⟨by dsimp only [uk]; linarith, by dsimp only [uk]; linarith⟩
    have huk_lt : ∀ k, uk k < 1 := fun k => by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      dsimp only [uk]; linarith
    have huk_lim : Tendsto uk atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa only [uk, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hlim_L : Tendsto (fun k => Riesz.meanAngle m q (uk k) / Riesz.meanAngle m 0 0) atTop
        (𝓝 ((∫ θ in Ioo 0 Real.pi, Riesz.shell m q 1 θ) / Riesz.meanAngle m 0 0)) := by
      refine Tendsto.div_const ?_ _
      have hrew : ∀ k, Riesz.meanAngle m q (uk k) = ∫ θ in Ioo 0 Real.pi, Riesz.shell m q (uk k) θ := fun k =>
        setIntegral_congr_set Ioo_ae_eq_Icc.symm
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (bound := fun _ => (2 : ℝ) ^ ((m : ℝ) + q))
        (fun k => (by unfold Riesz.shell Riesz.chord; fun_prop : Measurable (Riesz.shell m q (uk k))).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (fun k => (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by
          have hb := hshell_dom (uk k) (huk_mem k) θ hθ
          rw [Real.norm_of_nonneg hb.1]; exact hb.2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hchord1 : 0 < Riesz.chord 1 θ := by
        have hsin_half : 0 < Real.sin (θ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        unfold Riesz.chord; rw [hcos]; nlinarith
      have hcont : ContinuousAt (fun u => Riesz.shell m q u θ) 1 := by
        unfold Riesz.shell Riesz.chord
        exact continuousAt_const.mul
          (((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).add
            (continuousAt_id.pow 2)).rpow_const (Or.inl hchord1.ne'))
      exact hcont.tendsto.comp huk_lim
    have hlim_R : Tendsto (fun k => ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) (uk k ^ 2) /
          ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1)) atTop
        (𝓝 (ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) 1 /
          ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1))) := by
      refine Tendsto.div_const ?_ _
      unfold ekInt
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x => x ^ ((((m : ℝ) + 2) - E.α) / 2 - 1) * (1 - x) ^ (E.α / 2 - 1))
        (fun k => (by fun_prop : Measurable (fun x : ℝ =>
          x ^ ((((m : ℝ) + 2) - E.α) / 2 - 1) * (1 - x) ^ (E.α / 2 - 1) * (1 - uk k ^ 2 * x) ^ (E.α / 2 - 1))).aestronglyMeasurable)
        (ekBase_int ha hp)
        (fun k => (ae_restrict_mem measurableSet_Ioo).mono fun x hx => by
          have hu0 : 0 ≤ uk k ^ 2 := sq_nonneg _
          have hu1 : uk k ^ 2 ≤ 1 := by nlinarith [(huk_mem k).1, (huk_mem k).2]
          have h1ux_pos : 0 < 1 - uk k ^ 2 * x := by nlinarith [hx.1, hx.2]
          have h1ux_le1 : 1 - uk k ^ 2 * x ≤ 1 := by nlinarith [hx.1]
          have hpow : (1 - uk k ^ 2 * x) ^ (E.α / 2 - 1) ≤ 1 :=
            (rpow_le_rpow h1ux_pos.le h1ux_le1 hp).trans_eq (one_rpow _)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hx.1.le _)
            (rpow_nonneg (sub_pos.mpr hx.2).le _)) (rpow_nonneg h1ux_pos.le _))]
          exact mul_le_of_le_one_right (mul_nonneg (rpow_nonneg hx.1.le _)
            (rpow_nonneg (sub_pos.mpr hx.2).le _)) hpow) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : 0 < 1 - 1 * x := by linarith [hx.2]
      have hcont : ContinuousAt (fun u : ℝ => x ^ ((((m : ℝ) + 2) - E.α) / 2 - 1) * (1 - x) ^ (E.α / 2 - 1) *
          (1 - u ^ 2 * x) ^ (E.α / 2 - 1)) 1 :=
        continuousAt_const.mul
          ((continuousAt_const.sub ((continuousAt_id.pow 2).mul continuousAt_const)).rpow_const
            (Or.inl (by simpa using h1x.ne')))
      simpa only [Function.comp_def, one_pow, one_mul] using hcont.tendsto.comp huk_lim
    have heq_k : ∀ k, Riesz.meanAngle m q (uk k) / Riesz.meanAngle m 0 0 =
        ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) (uk k ^ 2) /
          ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) := fun k =>
      meanAngle_eq_ek m hα2 hαn ⟨by linarith [(huk_mem k).1], huk_lt k⟩
    have heq_lim := tendsto_nhds_unique hlim_L (hlim_R.congr fun k => (heq_k k).symm)
    rw [hG0_shell]
    dsimp only [c₀]
    calc (SecantSpectrum.surface (m + 1)).real univ * ∫ θ in Ioo 0 Real.pi, Riesz.shell m q 1 θ
        = ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
            ((∫ θ in Ioo 0 Real.pi, Riesz.shell m q 1 θ) / Riesz.meanAngle m 0 0) := by
          field_simp [hM0.ne']
      _ = ((SecantSpectrum.surface (m + 1)).real univ * Riesz.meanAngle m 0 0) *
            (ekInt ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1) 1 /
              ekBeta ((((m : ℝ) + 2) - E.α) / 2) (E.α / 2 - 1)) := by rw [heq_lim]
  -- Combine `hne`, `hG0`, and `ekFactor_conv_eq`!
  refine ⟨C_G, hCG_pos, fun t s => ?_⟩
  rw [ekFactor_conv_eq hA hB hp t s, hAB2]
  by_cases hts : t = s
  · subst hts
    simp only [sub_self, neg_zero, max_self, mul_zero, Real.exp_zero, abs_zero]
    rw [hG0]; unfold C_G; ring
  · rw [hne t s hts]; unfold C_G; ring

/-- Strict positivity of `S.G` EVERYWHERE on `ℝ` (including `z = 0`) when `2 ≤ E.α`. -/
lemma G_pos_of_ge_two (hα2 : 2 ≤ E.α) (z : ℝ) : 0 < S.G z := by
  by_cases hz : z = 0
  · subst hz
    obtain ⟨C_G, hCG, hconv⟩ := S.G_eq_ek_conv hα2
    have h0 := hconv 0 0
    rw [sub_self, ekFactor_conv_eq S.ids.A_pos S.ids.B_pos (by linarith)] at h0
    simp only [sub_self, neg_zero, max_self, mul_zero, Real.exp_zero, abs_zero] at h0
    rw [h0]
    exact mul_pos hCG (mul_pos (by norm_num) (ekInt_pos (by linarith [S.ids.A_pos, S.ids.B_pos])
      (by linarith) le_rfl))
  · exact S.G_pos_of_ne hz

/-- **Appendix A (Proposition `prop:app-tp2`):** For all `2 ≤ E.α < n`, the cylindrical kernel
`fun t s => S.G (t - s)` satisfies both `Hardy.TP2` and `Hardy.OverlapStrict`! -/
lemma G_tp2_high_order (hα2 : 2 ≤ E.α) :
    Hardy.TP2 (fun t s => S.G (t - s)) ∧ Hardy.OverlapStrict (fun t s => S.G (t - s)) := by
  have hA : 0 < E.a - E.β := S.ids.A_pos
  have hB : 0 < E.b - E.γ := S.ids.B_pos
  have hAB : 0 < (E.a - E.β) + (E.b - E.γ) := add_pos hA hB
  obtain ⟨C_G, hCG, hconv⟩ := S.G_eq_ek_conv hα2
  rcases hα2.eq_or_lt with hα_eq | hα_gt
  · -- Case `α = 2`: `p = 0`, explicit exponential kernel `G(w) = c * exp (-B * w_+ - A * w_-)`!
    have hp0 : E.α / 2 - 1 = 0 := by linarith
    have hform : ∃ c > (0 : ℝ), ∀ t s : ℝ,
        S.G (t - s) = c * Real.exp (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) := by
      let c : ℝ := C_G * ((1 / 2 : ℝ) * ekInt (((E.a - E.β) + (E.b - E.γ)) / 2) 0 1)
      have hc : 0 < c := mul_pos hCG (mul_pos (by norm_num) (ekInt_pos (by linarith) le_rfl le_rfl))
      refine ⟨c, hc, fun t s => ?_⟩
      rw [hconv t s, ekFactor_conv_eq hA hB (by linarith) t s, hp0]
      have hek : ekInt (((E.a - E.β) + (E.b - E.γ)) / 2) 0 (Real.exp (-2 * |t - s|)) =
          ekInt (((E.a - E.β) + (E.b - E.γ)) / 2) 0 1 := by unfold ekInt; simp
      rw [hek]; dsimp only [c]; ring
    obtain ⟨c, hc, hG_exp⟩ := hform
    have hexp_diff : ∀ x t y s : ℝ,
        (-(E.b - E.γ) * max (x - y) 0 - (E.a - E.β) * max (-(x - y)) 0) +
          (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) -
        ((-(E.b - E.γ) * max (x - s) 0 - (E.a - E.β) * max (-(x - s)) 0) +
          (-(E.b - E.γ) * max (t - y) 0 - (E.a - E.β) * max (-(t - y)) 0)) =
        ((E.a - E.β) + (E.b - E.γ)) * (max x s + max t y - max x y - max t s) := by
      intro x t y s
      have h1 : ∀ u v : ℝ, -(E.b - E.γ) * max (u - v) 0 - (E.a - E.β) * max (-(u - v)) 0 =
          (E.a - E.β) * u + (E.b - E.γ) * v - ((E.a - E.β) + (E.b - E.γ)) * max u v := fun u v => by
        rcases le_total u v with h | h
        · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith)]; ring
      rw [h1 x y, h1 t s, h1 x s, h1 t y]; ring
    constructor
    · intro x t y s hxt hys
      dsimp only
      rw [hG_exp x s, hG_exp t y, hG_exp x y, hG_exp t s]
      have hmax_nn : 0 ≤ max x s + max t y - max x y - max t s := by
        simp only [max_def]; split_ifs <;> linarith
      have hle := Real.exp_le_exp.mpr (show
          (-(E.b - E.γ) * max (x - s) 0 - (E.a - E.β) * max (-(x - s)) 0) +
            (-(E.b - E.γ) * max (t - y) 0 - (E.a - E.β) * max (-(t - y)) 0) ≤
          (-(E.b - E.γ) * max (x - y) 0 - (E.a - E.β) * max (-(x - y)) 0) +
            (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) by
        linarith [hexp_diff x t y s, mul_nonneg hAB.le hmax_nn])
      calc c * Real.exp _ * (c * Real.exp _) = c ^ 2 * Real.exp (_ + _) := by rw [Real.exp_add]; ring
        _ ≤ c ^ 2 * Real.exp (_ + _) := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
        _ = c * Real.exp _ * (c * Real.exp _) := by rw [Real.exp_add]; ring
    · intro x t y s hx hy
      dsimp only
      rw [hG_exp x s, hG_exp t y, hG_exp x y, hG_exp t s]
      have hx1 : x < t := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : x < s := lt_of_lt_of_le hx (min_le_right _ _)
      have hy1 : y < t := lt_of_lt_of_le hy (min_le_left _ _)
      have hy2 : y < s := lt_of_lt_of_le hy (min_le_right _ _)
      have hmax_pos : 0 < max x s + max t y - max x y - max t s := by
        simp only [max_def]; split_ifs <;> linarith
      have hlt := Real.exp_lt_exp.mpr (show
          (-(E.b - E.γ) * max (x - s) 0 - (E.a - E.β) * max (-(x - s)) 0) +
            (-(E.b - E.γ) * max (t - y) 0 - (E.a - E.β) * max (-(t - y)) 0) <
          (-(E.b - E.γ) * max (x - y) 0 - (E.a - E.β) * max (-(x - y)) 0) +
            (-(E.b - E.γ) * max (t - s) 0 - (E.a - E.β) * max (-(t - s)) 0) by
        linarith [hexp_diff x t y s, mul_pos hAB hmax_pos])
      calc c * Real.exp _ * (c * Real.exp _) = c ^ 2 * Real.exp (_ + _) := by rw [Real.exp_add]; ring
        _ < c ^ 2 * Real.exp (_ + _) := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hc)
        _ = c * Real.exp _ * (c * Real.exp _) := by rw [Real.exp_add]; ring
  · -- Case `2 < α < n`: strict `TP₂` EVERYWHERE via symmetrized Cauchy–Binet composition!
    have hp : 0 < E.α / 2 - 1 := by linarith
    let A := E.a - E.β
    let B := E.b - E.γ
    let p := E.α / 2 - 1
    have hstrict : ∀ x t y s : ℝ, x < t → y < s →
        S.G (x - s) * S.G (t - y) < S.G (x - y) * S.G (t - s) := by
      intro x t y s hxt hys
      rw [hconv x s, hconv t y, hconv x y, hconv t s]
      -- Integrability of the single-variable convolutions `z ↦ ekFactor A p (z - u) * ekFactor B p (z - v)`
      have h1int : ∀ u v : ℝ, Integrable (fun z : ℝ => ekFactor A p (z - u) * ekFactor B p (z - v)) volume := by
        intro u v
        have hA_int : Integrable (fun z : ℝ => ekFactor A p (z - u)) volume :=
          (ekFactor_integrable hA hp.le).comp_sub_right u
        have hB_le : ∀ z, ekFactor B p (z - v) ≤ 1 := fun z => by
          unfold ekFactor; split_ifs with h
          · exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by nlinarith)) (rpow_nonneg (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le _)
              ((rpow_le_rpow (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le (by linarith [Real.exp_pos (-2 * (z - v))]) hp.le).trans_eq (one_rpow p))
          · exact zero_le_one
        refine hA_int.mono' (((ekFactor_measurable A p).comp (measurable_id.sub measurable_const)).mul
          ((ekFactor_measurable B p).comp (measurable_id.sub measurable_const))).aestronglyMeasurable (.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (ekFactor_nonneg _) (ekFactor_nonneg _))]
        exact mul_le_of_le_one_right (ekFactor_nonneg _) (hB_le z)
      let f1 : ℝ × ℝ → ℝ := fun q =>
        ekFactor A p (q.1 - x) * ekFactor B p (q.1 - y) * (ekFactor A p (q.2 - t) * ekFactor B p (q.2 - s))
      let f2 : ℝ × ℝ → ℝ := fun q =>
        ekFactor A p (q.1 - x) * ekFactor B p (q.1 - s) * (ekFactor A p (q.2 - t) * ekFactor B p (q.2 - y))
      let Δ : ℝ × ℝ → ℝ := fun q =>
        (ekFactor A p (q.1 - x) * ekFactor A p (q.2 - t) - ekFactor A p (q.1 - t) * ekFactor A p (q.2 - x)) *
        (ekFactor B p (q.1 - y) * ekFactor B p (q.2 - s) - ekFactor B p (q.1 - s) * ekFactor B p (q.2 - y))
      have hf1_int : Integrable f1 (volume.prod volume) := (h1int x y).mul_prod (h1int t s)
      have hf2_int : Integrable f2 (volume.prod volume) := (h1int x s).mul_prod (h1int t y)
      have hD_int : Integrable Δ (volume.prod volume) := by
        have hswap1 : Integrable (f1 ∘ Prod.swap) (volume.prod volume) :=
          Measure.measurePreserving_swap.integrable_comp_of_integrable hf1_int
        have hswap2 : Integrable (f2 ∘ Prod.swap) (volume.prod volume) :=
          Measure.measurePreserving_swap.integrable_comp_of_integrable hf2_int
        refine ((hf1_int.sub hf2_int).add (hswap1.sub hswap2)).congr (.of_forall fun q => ?_)
        dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_def, Prod.swap, f1, f2, Δ]; ring
      have hcb : (∫ z, ekFactor A p (z - x) * ekFactor B p (z - y)) *
          (∫ z, ekFactor A p (z - t) * ekFactor B p (z - s)) -
        (∫ z, ekFactor A p (z - x) * ekFactor B p (z - s)) *
          (∫ z, ekFactor A p (z - t) * ekFactor B p (z - y)) =
        (1 / 2 : ℝ) * ∫ q : ℝ × ℝ, Δ q ∂(volume.prod volume) := by
        have hI1 : (∫ q : ℝ × ℝ, f1 q ∂(volume.prod volume)) =
            (∫ z, ekFactor A p (z - x) * ekFactor B p (z - y)) *
              (∫ z, ekFactor A p (z - t) * ekFactor B p (z - s)) :=
          integral_prod_mul (fun z => ekFactor A p (z - x) * ekFactor B p (z - y))
            (fun z => ekFactor A p (z - t) * ekFactor B p (z - s))
        have hI2 : (∫ q : ℝ × ℝ, f2 q ∂(volume.prod volume)) =
            (∫ z, ekFactor A p (z - x) * ekFactor B p (z - s)) *
              (∫ z, ekFactor A p (z - t) * ekFactor B p (z - y)) :=
          integral_prod_mul (fun z => ekFactor A p (z - x) * ekFactor B p (z - s))
            (fun z => ekFactor A p (z - t) * ekFactor B p (z - y))
        have hS1 : (∫ q : ℝ × ℝ, (f1 ∘ Prod.swap) q ∂(volume.prod volume)) =
            ∫ q : ℝ × ℝ, f1 q ∂(volume.prod volume) :=
          Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f1
        have hS2 : (∫ q : ℝ × ℝ, (f2 ∘ Prod.swap) q ∂(volume.prod volume)) =
            ∫ q : ℝ × ℝ, f2 q ∂(volume.prod volume) :=
          Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f2
        have hsum : (∫ q : ℝ × ℝ, Δ q ∂(volume.prod volume)) =
            2 * ((∫ q : ℝ × ℝ, f1 q ∂(volume.prod volume)) - ∫ q : ℝ × ℝ, f2 q ∂(volume.prod volume)) := by
          have hswap1 : Integrable (f1 ∘ Prod.swap) (volume.prod volume) :=
            Measure.measurePreserving_swap.integrable_comp_of_integrable hf1_int
          have hswap2 : Integrable (f2 ∘ Prod.swap) (volume.prod volume) :=
            Measure.measurePreserving_swap.integrable_comp_of_integrable hf2_int
          have heq : ∀ q, Δ q = (f1 q - f2 q) + ((f1 ∘ Prod.swap) q - (f2 ∘ Prod.swap) q) := fun q => by
            dsimp only [Function.comp_def, Prod.swap, f1, f2, Δ]; ring
          have h12 : Integrable (fun q => f1 q - f2 q) (volume.prod volume) := hf1_int.sub hf2_int
          have hs12 : Integrable (fun q => (f1 ∘ Prod.swap) q - (f2 ∘ Prod.swap) q) (volume.prod volume) :=
            hswap1.sub hswap2
          simp_rw [heq]
          rw [integral_add h12 hs12, integral_sub hf1_int hf2_int, integral_sub hswap1 hswap2, hS1, hS2]; ring
        rw [hsum, hI1, hI2]; ring
      have hD_nn : ∀ q : ℝ × ℝ, 0 ≤ Δ q := fun ⟨z₁, z₂⟩ => by
        dsimp only [Δ]
        rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
        · exact mul_nonneg (ekFactor_minor (c := A) hp hxt hlt).1 (ekFactor_minor (c := B) hp hys hlt).1
        · rw [mul_comm (ekFactor A p (z₁ - t)), sub_self, zero_mul]
        · have h1 := (ekFactor_minor (c := A) hp hxt hgt).1
          have h2 := (ekFactor_minor (c := B) hp hys hgt).1
          nlinarith
      -- Strictly positive on the nonempty open set `U = {(z₁, z₂) | M < z₁ ∧ z₁ < z₂}`!
      let M : ℝ := max t s
      let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | M < q.1 ∧ q.1 < q.2}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
      have hU_pos : 0 < (volume.prod volume) U :=
        hU_open.measure_pos _ ⟨(M + 1, M + 2), ⟨by linarith, by linarith⟩⟩
      have hU_int_pos : 0 < ∫ q in U, Δ q ∂(volume.prod volume) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hU_open.measurableSet).mono fun q _ => hD_nn q) hD_int.integrableOn]
        have hsub : U ⊆ Function.support Δ ∩ U := fun ⟨z₁, z₂⟩ hq =>
          ⟨ne_of_gt (mul_pos ((ekFactor_minor (c := A) hp hxt hq.2).2 (lt_of_le_of_lt (le_max_left t s) hq.1))
            ((ekFactor_minor (c := B) hp hys hq.2).2 (lt_of_le_of_lt (le_max_right t s) hq.1))), hq⟩
        exact hU_pos.trans_le (measure_mono hsub)
      have hint_pos : 0 < ∫ q : ℝ × ℝ, Δ q ∂(volume.prod volume) :=
        hU_int_pos.trans_le (setIntegral_le_integral hD_int (.of_forall hD_nn))
      have hdiff_pos : 0 < C_G ^ 2 * ((1 / 2 : ℝ) * ∫ q : ℝ × ℝ, Δ q ∂(volume.prod volume)) :=
        mul_pos (sq_pos_of_pos hCG) (mul_pos (by norm_num) hint_pos)
      rw [← hcb] at hdiff_pos
      linarith
    exact ⟨fun x t y s hxt hys => (hstrict x t y s hxt hys).le,
      fun x t y s hx hy => hstrict x t y s (lt_of_lt_of_le hx (min_le_left _ _))
        (lt_of_lt_of_le hy (min_le_right _ _))⟩

/-- **Weighted `TP₂` and `OverlapStrict` for the normalized cylindrical kernel `S.cylKernel`**
for ALL `2 ≤ E.α < n` via `Hardy.weighted_minors`! -/
lemma cylKernel_tp2 (hα2 : 2 ≤ E.α) :
    Hardy.TP2 S.cylKernel ∧ Hardy.OverlapStrict S.cylKernel ∧ ∀ t s : ℝ, 0 < S.cylKernel t s := by
  have hG := S.G_tp2_high_order hα2
  have hrew : S.cylKernel = fun t s => (S.cylMass / S.uLog t) * S.G (t - s) * (S.vLog s)⁻¹ := by
    funext t s; unfold cylKernel; ring
  rw [hrew]
  obtain ⟨htp, hov⟩ := Hardy.weighted_minors (u := fun t => S.cylMass / S.uLog t)
    (v := fun s => (S.vLog s)⁻¹) (fun t => div_pos S.cylMass_pos (S.uLog_pos t))
    (fun s => inv_pos.mpr (S.vLog_pos s)) hG.1 hG.2
  exact ⟨htp, hov, fun t s => mul_pos (mul_pos (div_pos S.cylMass_pos (S.uLog_pos t))
    (S.G_pos_of_ge_two hα2 (t - s))) (inv_pos.mpr (S.vLog_pos s))⟩

/-- **Strict Hardy positivity for `2 ≤ E.α < n`** via `Hardy.tp2_transfer_ae`! -/
lemma cylHardy_positive (hα2 : 2 ≤ E.α) :
    ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < Hardy.L S.cylMu S.cylNu S.cylKernel t s := by
  have := S.cylMu_prob
  have := S.cylNu_prob
  have := S.cylMu_nullSingleton
  have := S.cylNu_nullSingleton
  obtain ⟨htp, hov, hpos⟩ := S.cylKernel_tp2 hα2
  exact Hardy.tp2_transfer_ae htp hov S.cylLaw hpos
    (fun t => Hardy.M_pos (S.cylMu_Iio_pos t))
    (fun s => Hardy.M_pos (S.cylNu_Iio_pos s))

/-! ### Part 5E: Radial Spectral Gap, Simplicity, Morse Dichotomy & Full Kernel for `2 ≤ α < n` -/

/-- The Hardy-conjugated cylindrical operator `T = D_μ ∘ cylOp ∘ D_ν*`. -/
def cylT : Riesz.L2 S.cylNu →L[ℝ] Riesz.L2 S.cylMu :=
  @Riesz.conjugate S.cylMu S.cylNu S.cylMu_prob S.cylNu_prob
    S.cylMu_nullSingleton S.cylNu_nullSingleton S.cylOp

/-- Second radial singular value squared `‖cylT‖²` (equals `(S.radialData hα).second` for `E.α ≤ 2`
and extends uniformly to all `0 < E.α < n`). -/
def cylSecond : ℝ := ‖S.cylT‖ ^ 2

lemma cylT_compact : IsCompactOperator S.cylT := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  exact Riesz.compact_conjugate S.cylOp_compact

lemma cylT_represents : Riesz.Represents S.cylT (Hardy.L S.cylMu S.cylNu S.cylKernel) := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  exact Riesz.represents_conjugate S.cylLaw S.cylKernel_meas
    (.of_forall fun t => .of_forall (S.cylKernel_nonneg t)) S.cylOp_represents

lemma cylPrincipal_exists (hα2 : 2 ≤ E.α) :
    ∃ v : Riesz.L2 S.cylMu, ‖v‖ = 1 ∧ (∀ᵐ t ∂S.cylMu, 0 < v t) ∧
      ‖(S.cylT†) v‖ = ‖S.cylT‖ ∧
      ∀ u : Riesz.L2 S.cylMu, ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → ‖(S.cylT†) u‖ < ‖S.cylT‖ := by
  have := S.cylMu_prob; have := S.cylNu_prob
  exact (Riesz.radial_simplicity S.cylT_compact S.cylT_represents (S.cylHardy_positive hα2)).2

def cylPrincipal (hα2 : 2 ≤ E.α) : Riesz.L2 S.cylMu := (S.cylPrincipal_exists hα2).choose

/-- Third radial singular value squared (compression of `cylT` onto `(ℝ ∙ cylPrincipal)ᗮ`). -/
def cylThird (hα2 : 2 ≤ E.α) : ℝ :=
  ‖(ℝ ∙ S.cylPrincipal hα2)ᗮ.orthogonalProjectionOnto ∘L S.cylT‖ ^ 2

/-- **Radial spectral gap for `2 ≤ E.α < n`:** `‖S.cylOp‖ = 1` and `0 < cylThird < cylSecond < 1`. -/
lemma cyl_gap (hα2 : 2 ≤ E.α) :
    ‖S.cylOp‖ = 1 ∧ S.cylThird hα2 < S.cylSecond ∧ S.cylSecond < 1 := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have hpos : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < S.cylKernel t s :=
    .of_forall fun t => .of_forall ((S.cylKernel_tp2 hα2).2.2 t)
  have hsec := Riesz.second_radial S.cylLaw S.cylKernel_meas hpos S.cylOp_represents S.cylOp_compact
    (S.cylHardy_positive hα2)
  have hsec_lt : S.cylSecond < 1 :=
    (pow_lt_pow_left₀ hsec.2.2.1 (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).trans_eq (one_pow 2)
  have hthird_lt : S.cylThird hα2 < S.cylSecond := by
    have hgen : ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (T : Riesz.L2 ν →L[ℝ] Riesz.L2 μ) (v : Riesz.L2 μ),
        IsCompactOperator T → 0 < ‖T‖ →
        (∀ u : Riesz.L2 μ, ‖u‖ = 1 → ⟪u, v⟫_ℝ = 0 → ‖(T†) u‖ < ‖T‖) →
        ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L T‖ ^ 2 < ‖T‖ ^ 2 := by
      intro μ ν _ _ T v hT ht hbelow
      let B := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L T
      change ‖B‖ ^ 2 < ‖T‖ ^ 2
      refine pow_lt_pow_left₀ ?_ (norm_nonneg B) (by decide : (2 : ℕ) ≠ 0)
      by_cases h : 0 < ‖B‖
      · obtain ⟨u, hu, he⟩ := Riesz.compact_max (hT.clm_comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto) h
        have ho : ⟪(u : Riesz.L2 μ), v⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp u.property _ (Submodule.mem_span_singleton_self _)
        change ‖B‖ < ‖T‖
        rw [← he, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
        exact hbelow u hu ho
      · exact (le_of_not_gt h).trans_lt ht
    exact hgen S.cylT (S.cylPrincipal hα2) S.cylT_compact
      (Riesz.norm_positive S.cylT_represents (S.cylHardy_positive hα2))
      (S.cylPrincipal_exists hα2).choose_spec.2.2.2
  exact ⟨hsec.1, hthird_lt, hsec_lt⟩

/-- **Radial Morse occurrence dichotomy for `2 ≤ E.α < n`:** either `E.P * E.Q * cylSecond = 1`
or `1 ≤ E.P * E.Q * cylThird`. -/
lemma cyl_occurrence (hα2 : 2 ≤ E.α) :
    E.P * E.Q * S.cylSecond = 1 ∨ 1 ≤ E.P * E.Q * S.cylThird hα2 := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have hp : 0 < E.P * E.Q := mul_pos S.ids.P_pos S.ids.Q_pos
  have hne : E.P * E.Q ≠ 1 := (sub_pos.mp S.ids.product_pos).ne'
  have hpos : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < S.cylKernel t s :=
    .of_forall fun t => .of_forall ((S.cylKernel_tp2 hα2).2.2 t)
  let f := S.cylDilation
  have hf : f ≠ 0 := S.cylDilation_spec.1
  have he : f = (E.P * E.Q) • S.cylOp ((S.cylOp†) f) := S.cylDilation_spec.2.2
  have cen : Riesz.Centered f := by
    have eq := congrArg (fun u => ⟪u, Riesz.unitFn S.cylMu⟫_ℝ) he
    have col := Riesz.col_unit S.cylLaw S.cylKernel_meas
      (hpos.mono fun _ hh => hh.mono fun _ hh' => hh'.le) S.cylOp_represents
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit S.cylLaw S.cylOp_represents,
      Riesz.unit_inner] at eq
    exact (mul_eq_zero.mp (show (E.P * E.Q - 1) * (∫ t, f t ∂S.cylMu) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hne)
  have right : Riesz.Centered ((S.cylOp†) f) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
      Riesz.row_unit S.cylLaw S.cylOp_represents, Riesz.unit_inner]
    exact cen
  let x := Riesz.Dop S.cylMu f
  have nx : x ≠ 0 := fun h => hf (by unfold x at h; rw [← Riesz.Dop_inverse cen, h, map_zero])
  have eq : x = (E.P * E.Q) • S.cylT ((S.cylT†) x) := by
    simp only [x, cylT, Riesz.conjugate, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      Riesz.Dop_inverse cen, Riesz.Dop_inverse right]
    exact (congrArg (Riesz.Dop S.cylMu) he).trans (map_smul _ _ _)
  have ht := Riesz.norm_positive S.cylT_represents (S.cylHardy_positive hα2)
  have top : S.cylT ((S.cylT†) (S.cylPrincipal hα2)) = S.cylSecond • S.cylPrincipal hα2 :=
    Riesz.gram_top ht (S.cylPrincipal_exists hα2).choose_spec.1
      (S.cylPrincipal_exists hα2).choose_spec.2.2.1
  have ip := congrArg (fun y => ⟪y, S.cylPrincipal hα2⟫_ℝ) eq
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right S.cylT,
    ContinuousLinearMap.adjoint_inner_left S.cylT, top, real_inner_smul_right] at ip
  by_cases h : E.P * E.Q * S.cylSecond = 1
  · exact Or.inl h
  right
  have hz : ⟪x, S.cylPrincipal hα2⟫_ℝ = 0 :=
    (mul_eq_zero.mp (show (E.P * E.Q * S.cylSecond - 1) * ⟪x, S.cylPrincipal hα2⟫_ℝ = 0 by
      rw [sub_mul, one_mul, mul_assoc, ← ip, sub_self])).resolve_left (sub_ne_zero.mpr h)
  let z : (ℝ ∙ S.cylPrincipal hα2)ᗮ := ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hz⟩
  let B := (ℝ ∙ S.cylPrincipal hα2)ᗮ.orthogonalProjectionOnto ∘L S.cylT
  have bound : ‖(S.cylT†) x‖ ≤ ‖B‖ * ‖x‖ := by
    have b : ‖(B†) z‖ ≤ ‖B‖ * ‖z‖ := by simpa using (B†).le_opNorm z
    unfold B at b
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto] at b
    exact b
  have en := congrArg (fun y => ⟪y, x⟫_ℝ) eq
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right S.cylT,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at en
  have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) hp.le
  rw [← en, mul_pow, ← mul_assoc] at le
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact le) (pow_pos (norm_pos_iff.mpr nx) 2)

/-- **Radial dilation line for `2 ≤ E.α < n`:** when `E.P * E.Q * S.cylSecond = 1`, the radial
sector of `S.linKer` is 1-dimensional, spanned by `S.dilationMode`. -/
lemma cyl_dilation_line (hα2 : 2 ≤ E.α) (hm : E.P * E.Q * S.cylSecond = 1) :
    OddReflection.DilationLine S.linKer S.reflectIso S.dilationMode := by
  have := S.cylMu_prob; have := S.cylNu_prob
  have := S.cylMu_nullSingleton; have := S.cylNu_nullSingleton
  have hp : 0 < E.P * E.Q := mul_pos S.ids.P_pos S.ids.Q_pos
  have hne : E.P * E.Q ≠ 1 := (sub_pos.mp S.ids.product_pos).ne'
  have hpos : ∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < S.cylKernel t s :=
    .of_forall fun t => .of_forall ((S.cylKernel_tp2 hα2).2.2 t)
  let P_rad : Lp ℝ 2 S.probU →L[ℝ] Riesz.L2 S.radMu := (S.pullU.toContinuousLinearMap)†
  have hP_pull : ∀ f : Riesz.L2 S.radMu, P_rad (S.pullU f) = f := fun f => by
    apply ext_inner_right ℝ; intro g; dsimp only [P_rad]
    rw [ContinuousLinearMap.adjoint_inner_left]; exact S.pullU.inner_map_map f g
  let X_cyl : Lp ℝ 2 S.probU →ₗ[ℝ] Riesz.L2 S.cylMu :=
    S.expIsoU.toLinearIsometry.toLinearMap.comp P_rad.toLinearMap
  let J : Lp ℝ 2 S.probU →ₗ[ℝ] Riesz.L2 S.cylMu := (Riesz.Dop S.cylMu).toLinearMap.comp X_cyl
  have hadj_cyl : (S.cylOp†) = S.expIsoV.toLinearIsometry.toContinuousLinearMap.comp
      ((S.radOp†).comp S.expIsoU.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [S.cylOp_eq]; exact Compactness.adjoint_iso_conj S.expIsoU S.expIsoV S.radOp
  have hgram : ∀ x ∈ S.linKer, OddReflection.Radial S.reflectIso x →
      X_cyl x = (E.P * E.Q) • S.cylOp ((S.cylOp†) (X_cyl x)) := fun x hx hrad => by
    obtain ⟨f, rfl⟩ := S.ae_radial_of_radial hrad
    have hX : X_cyl (S.pullU f) = S.expIsoU f := by
      dsimp only [X_cyl]; rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hP_pull]; rfl
    rw [hX, hadj_cyl, S.cylOp_eq]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
    rw [← map_smul S.expIsoU]
    congr 1
    rw [S.mem_linKer_iff, ← S.pullV_radOp_adj, ← S.pullU_radOp, ← map_smul] at hx
    exact S.pullU.injective hx
  have hcen : ∀ x ∈ S.linKer, OddReflection.Radial S.reflectIso x → Riesz.Centered (X_cyl x) := fun x hx hrad => by
    have eq := congrArg (fun u => ⟪u, Riesz.unitFn S.cylMu⟫_ℝ) (hgram x hx hrad)
    have col := Riesz.col_unit S.cylLaw S.cylKernel_meas
      (hpos.mono fun _ hh => hh.mono fun _ hh' => hh'.le) S.cylOp_represents
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit S.cylLaw S.cylOp_represents,
      Riesz.unit_inner] at eq
    exact (mul_eq_zero.mp (show (E.P * E.Q - 1) * (∫ t, (X_cyl x) t ∂S.cylMu) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hne)
  have hfaithful : ∀ x ∈ S.linKer, OddReflection.Radial S.reflectIso x → J x = 0 → x = 0 := fun x hx hrad hJ => by
    have hX0 : X_cyl x = 0 := by
      have : Riesz.Dop S.cylMu (X_cyl x) = 0 := hJ
      rw [← Riesz.Dop_inverse (hcen x hx hrad), this, map_zero]
    obtain ⟨f, rfl⟩ := S.ae_radial_of_radial hrad
    have hX : X_cyl (S.pullU f) = S.expIsoU f := by
      dsimp only [X_cyl]; rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hP_pull]; rfl
    rw [hX] at hX0
    have hf0 : f = 0 := S.expIsoU.injective (hX0.trans (map_zero S.expIsoU).symm)
    rw [hf0, map_zero]
  have hthresh : ∀ x ∈ S.linKer, OddReflection.Radial S.reflectIso x →
      E.P * E.Q * ‖(S.cylT†) (J x)‖ ^ 2 = ‖J x‖ ^ 2 := fun x hx hrad => by
    change E.P * E.Q * ‖(S.cylT†) (Riesz.Dop S.cylMu (X_cyl x))‖ ^ 2 = ‖Riesz.Dop S.cylMu (X_cyl x)‖ ^ 2
    have he := congrArg (fun u => ⟪u, X_cyl x⟫_ℝ) (hgram x hx hrad)
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    have hnorm := (Riesz.lift_centered (Riesz.Dop S.cylMu (X_cyl x))).2
    rw [Riesz.Dop_inverse (hcen x hx hrad)] at hnorm
    unfold cylT
    rw [Riesz.transfer_norm S.cylLaw S.cylOp_represents (hcen x hx hrad), ← hnorm]
    exact he.symm
  obtain ⟨v, _, _, _, below⟩ := Riesz.radial_gap S.cylT_compact S.cylT_represents (S.cylHardy_positive hα2)
  have hzero : ∀ x ∈ S.linKer, OddReflection.Radial S.reflectIso x → ⟪J x, v⟫_ℝ = 0 → x = 0 := fun x hx hrad ho => by
    apply hfaithful x hx hrad
    by_contra hn
    let a := ‖J x‖⁻¹
    have hnorm : ‖J (a • x)‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    have hrad' : OddReflection.Radial S.reflectIso (a • x) := fun e he => by rw [map_smul, hrad e he]
    have eq := hthresh _ (S.linKer.smul_mem a hx) hrad'
    rw [hnorm, one_pow] at eq
    have lt := below _ hnorm (by rw [map_smul, real_inner_smul_left, ho, mul_zero])
    exact (mul_lt_mul_of_pos_left lt hp).ne (eq.trans hm.symm)
  have hd : ⟪J S.dilationMode, v⟫_ℝ ≠ 0 := fun h =>
    S.dilationMode_ne_zero (hzero _ S.dilationMode_mem_linKer S.dilationMode_radial h)
  refine ⟨S.dilationMode_ne_zero, S.dilationMode_mem_linKer, S.dilationMode_radial, fun x hx hrad => ?_⟩
  let a := ⟪J x, v⟫_ℝ / ⟪J S.dilationMode, v⟫_ℝ
  refine ⟨a, sub_eq_zero.mp (hzero _ (S.linKer.sub_mem hx (S.linKer.smul_mem a S.dilationMode_mem_linKer)) ?_ ?_)⟩
  · intro e he; rw [map_sub, map_smul, hrad e he, S.dilationMode_radial e he]
  · rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hd, sub_self]

end CenteredSolution

/-- **Target 3 (`high_order_transfer` for `2 ≤ E.α < n`):**
Connects `HardyIsometry`'s weighted `TP₂` transfer (`Hardy.weighted_minors`, `Hardy.tp2_transfer_ae`)
directly to `Global.Exponents n` for ALL `2 ≤ E.α < n`, discharging:
1. `Hardy.TP2`, `Hardy.OverlapStrict`, and global positivity of `S.cylKernel`;
2. Strict positivity of the Hardy-conjugated kernel `Hardy.L S.cylMu S.cylNu S.cylKernel`;
3. Radial normalization `‖S.cylOp‖ = 1` and strict spectral gap `cylThird < cylSecond < 1`;
4. The radial Morse occurrence dichotomy `E.P * E.Q * cylSecond = 1 ∨ 1 ≤ E.P * E.Q * cylThird`;
5. At the Morse threshold `E.P * E.Q * cylSecond = 1`: strict third-eigenvalue gap
   `E.P * E.Q * cylThird < 1` and the 1-dimensional radial `DilationLine` spanned by `S.dilationMode`. -/
theorem high_order_transfer (E : Exponents n) (hα2 : 2 ≤ E.α) (S : CenteredSolution E) :
    Hardy.TP2 S.cylKernel ∧
    Hardy.OverlapStrict S.cylKernel ∧
    (∀ t s : ℝ, 0 < S.cylKernel t s) ∧
    (∀ᵐ t ∂S.cylMu, ∀ᵐ s ∂S.cylNu, 0 < Hardy.L S.cylMu S.cylNu S.cylKernel t s) ∧
    ‖S.cylOp‖ = 1 ∧
    S.cylThird hα2 < S.cylSecond ∧
    S.cylSecond < 1 ∧
    (E.P * E.Q * S.cylSecond = 1 ∨ 1 ≤ E.P * E.Q * S.cylThird hα2) ∧
    (E.P * E.Q * S.cylSecond = 1 →
      E.P * E.Q * S.cylThird hα2 < 1 ∧
      OddReflection.DilationLine S.linKer S.reflectIso S.dilationMode) := by
  obtain ⟨htp, hov, hpos⟩ := S.cylKernel_tp2 hα2
  obtain ⟨hnorm, h32, h21⟩ := S.cyl_gap hα2
  refine ⟨htp, hov, hpos, S.cylHardy_positive hα2, hnorm, h32, h21, S.cyl_occurrence hα2, fun hm => ?_⟩
  exact ⟨(mul_lt_mul_of_pos_left h32 (mul_pos S.ids.P_pos S.ids.Q_pos)).trans_eq hm,
    S.cyl_dilation_line hα2 hm⟩

/-- **Weighted non-radial nondegeneracy in the high-order range `2 ≤ E.α < n`:** -/
theorem weighted_nondegeneracy_high_order (E : Exponents n) (hw : 0 < E.β + E.γ)
    (hα2 : 2 ≤ E.α) (S : CenteredSolution E) (hm : E.P * E.Q * S.cylSecond = 1) :
    E.P * E.Q * S.cylThird hα2 < 1 ∧
    S.linKer = ℝ ∙ S.dilationMode ∧
    Module.finrank ℝ S.linKer = 1 := by
  have ⟨h3, hline⟩ := (high_order_transfer E hα2 S).2.2.2.2.2.2.2.2 hm
  exact ⟨h3, OddReflection.weighted_kernel (S.weightedSystem hw) S.ids.P_pos S.ids.Q_pos
    E.admissible.left E.admissible.right hw hline⟩

/-- **Unweighted HLS non-radial nondegeneracy in the high-order range `2 ≤ E.α < n`:** -/
theorem hls_nondegeneracy_high_order (E : Exponents n) (hβ : E.β = 0) (hγ : E.γ = 0)
    (hα2 : 2 ≤ E.α) (S : CenteredSolution E) (hm : E.P * E.Q * S.cylSecond = 1) :
    E.P * E.Q * S.cylThird hα2 < 1 ∧
    S.linKer = LinearMap.range (OddReflection.modes (S.unweightedSystem hβ hγ) S.dilationMode) ∧
    Module.finrank ℝ S.linKer = n + 1 := by
  have ⟨h3, hline⟩ := (high_order_transfer E hα2 S).2.2.2.2.2.2.2.2 hm
  have hfull := OddReflection.full_kernel (S.unweightedSystem hβ hγ) hline
  have hdim : Module.finrank ℝ S.linKer = Module.finrank ℝ (Space n) + 1 := hfull.2
  exact ⟨h3, hfull.1, by simpa [Space] using hdim⟩

end HighOrderTransfer

end HlsLean.UnweightedCentering
