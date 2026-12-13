import HlsLean.Foundations.LeftEdgeGap
import HlsLean.Foundations.MorseCompactness
import HlsLean.Foundations.SecantSpectrum
import Scout2.LiebExistence

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import HlsLean.Foundations.LiebExistence
import HlsLean.Foundations.RieszRearrangement

/-!
# Uniform radial spectral gap and compactness on the sublinear strip

This file is independently checkable against the Phase 1 modules. The
two auxiliary namespaces below contain the proofs needed from the
concurrent Phase 2 developments, restricted to the dependencies of
unweighted centering and compactness of a closed segment. They use
distinct names so that importing the original modules remains possible.
-/

noncomputable section
namespace HlsLean.EdgeExtraction

/-! ## Unweighted centering, adapted from Phase 2B, UnweightedCentering.lean -/

namespace CenterProof

open MeasureTheory Set Filter Metric Real

open scoped Topology ENNReal NNReal InnerProductSpace

open Papers.arxiv_2607_05922

open HlsLean.OddReflection HlsLean.Global

section UnweightedRegularity

variable {n : ℕ}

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

private def phiOp (l P : ℝ) (aF bF u : Space n → ℝ) (x : Space n) : ℝ :=
  pot l aF x + pot l (fun y => bF y * pot l (fun w => ‖u w‖ ^ P) y ^ (1 / P)) x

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

      let d₁ := η * d
      have hd₁0 : 0 < d₁ := mul_pos hη0 hd0
      have hd₁_lt_d : d₁ < d := mul_lt_of_lt_one_left hd0 hη1
      have hd₁_mem : MemLp z.1 (ENNReal.ofReal (1 / (E.P + 1) - d₁)⁻¹) volume := by
        refine memLp_between hP1_pos ?_ ?_ hz.2.1 hdk_mem
        · conv_lhs => rw [← inv_inv (E.P + 1)]
          exact (inv_le_inv₀ (inv_pos.mpr hP1_pos) (by linarith)).mpr (by rw [one_div]; linarith)
        · exact inv_le_inv₀ (by linarith) (by linarith) |>.mpr (by linarith)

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

section UnweightedMovingPlanes

variable {n : ℕ}

def bad0 (e : Space n) (m : ℝ) (U : Space n → ℝ) : Set (Space n) :=
  {x | inner ℝ x e < m ∧ U (reflectMovingPlane e m x) < U x}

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

  have hU₀_even : ∀ x, U₀ (-x) = U₀ x := by
    refine coord_flip_neg fun i x => ?_
    dsimp only [U₀]
    have hinner : inner ℝ x₀ (EuclideanSpace.single i (1 : ℝ)) = mCoord i := by
      simp [x₀, EuclideanSpace.inner_single_right]
    have hsh := reflectMovingPlane_add_right (e := EuclideanSpace.single i 1) (mCoord i) x x₀
    rw [hinner, sub_self] at hsh
    rw [← hsh]
    exact (hmCoord_sym i (x + x₀)).1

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

end UnweightedMovingPlanes

end CenterProof

/-! ## Closed segments, adapted from Phase 2C, UnconditionalPath.lean -/

namespace SegmentProof

open MeasureTheory Set Filter Topology PDE.Analysis.Rearrangement

open scoped ENNReal ZeroAtInfty RealInnerProductSpace InnerProduct

open HlsLean HlsLean.Global HlsLean.OddReflection

section Tier2

section ContinuationSegment

def anchorβ {n : ℕ} (e : Exponents n) : ℝ :=
  if e.β < e.α / 2 ∧ e.γ < e.α / 2 then e.β else e.β / 2

def anchorγ {n : ℕ} (e : Exponents n) : ℝ :=
  if e.β < e.α / 2 ∧ e.γ < e.α / 2 then e.γ else e.γ / 2

lemma anchorβ_nonneg {n : ℕ} (e : Exponents n) : 0 ≤ anchorβ e := by
  unfold anchorβ
  split_ifs
  · exact e.admissible.left
  · exact div_nonneg e.admissible.left zero_le_two

lemma anchorγ_nonneg {n : ℕ} (e : Exponents n) : 0 ≤ anchorγ e := by
  unfold anchorγ
  split_ifs
  · exact e.admissible.right
  · exact div_nonneg e.admissible.right zero_le_two

lemma anchorβ_lt_half_alpha {n : ℕ} (e : Exponents n) : anchorβ e < e.α / 2 := by
  unfold anchorβ
  split_ifs with h
  · exact h.1
  · linarith [e.admissible.strict, e.admissible.right]

lemma anchorγ_lt_half_alpha {n : ℕ} (e : Exponents n) : anchorγ e < e.α / 2 := by
  unfold anchorγ
  split_ifs with h
  · exact h.2
  · linarith [e.admissible.strict, e.admissible.left]

lemma anchor_weights_sum_lt {n : ℕ} (e : Exponents n) : anchorβ e + anchorγ e < e.α := by
  linarith [anchorβ_lt_half_alpha e, anchorγ_lt_half_alpha e]

lemma anchor_weights_zero {n : ℕ} (e : Exponents n) (hβ : e.β = 0) (hγ : e.γ = 0) :
    anchorβ e = 0 ∧ anchorγ e = 0 := by
  unfold anchorβ anchorγ
  split_ifs <;> simp [hβ, hγ]

def pathA {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * (((n : ℝ) - e.α) / 2) + t * (e.a - e.β)

def pathB {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * (((n : ℝ) - e.α) / 2) + t * (e.b - e.γ)

def pathβ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * anchorβ e + t * e.β

def pathγ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ :=
  (1 - t) * anchorγ e + t * e.γ

def patha {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := pathA e t + pathβ e t

def pathb {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := pathB e t + pathγ e t

def pathP {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := (n : ℝ) / patha e t - 1

def pathQ {n : ℕ} (e : Exponents n) (t : ℝ) : ℝ := (n : ℝ) / pathb e t - 1

def cylOfExponents {n : ℕ} (E : Exponents n) : TailsAndChart.Cylinder where
  A := E.a - E.β
  B := E.b - E.γ
  P := E.P
  Q := E.Q
  G := MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n)

def pathCylinder {n : ℕ} (e : Exponents n) (t : ℝ) : TailsAndChart.Cylinder where
  A := pathA e t
  B := pathB e t
  P := pathP e t
  Q := pathQ e t
  G := MovingPlanes.sphericalLag ((n : ℝ) - e.α) (pathA e t) (pathB e t) (SecantSpectrum.standardPole n)

theorem pathA_add_pathB {n : ℕ} (e : Exponents n) (t : ℝ) :
    pathA e t + pathB e t = (n : ℝ) - e.α := by
  have hs : e.a - e.β + (e.b - e.γ) = (n : ℝ) - e.α := (Riesz.steinWeiss e.admissible).sumAB
  unfold pathA pathB
  linear_combination t * hs

lemma pathA_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathA e t := by
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hA1 : 0 < e.a - e.β := (Riesz.steinWeiss e.admissible).A_pos
  unfold pathA
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp; linarith
  · have h1 : 0 ≤ (1 - t) * (((n : ℝ) - e.α) / 2) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
    have h2 : 0 < t * (e.a - e.β) := mul_pos ht0 hA1
    linarith

lemma pathB_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathB e t := by
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hB1 : 0 < e.b - e.γ := (Riesz.steinWeiss e.admissible).B_pos
  unfold pathB
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp; linarith
  · have h1 : 0 ≤ (1 - t) * (((n : ℝ) - e.α) / 2) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
    have h2 : 0 < t * (e.b - e.γ) := mul_pos ht0 hB1
    linarith

lemma pathβ_nonneg {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ pathβ e t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (anchorβ_nonneg e))
    (mul_nonneg ht.1 e.admissible.left)

lemma pathγ_nonneg {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ pathγ e t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (anchorγ_nonneg e))
    (mul_nonneg ht.1 e.admissible.right)

lemma pathβ_add_pathγ_lt {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathβ e t + pathγ e t < e.α := by
  have h0 : anchorβ e + anchorγ e < e.α := anchor_weights_sum_lt e
  have h1 : e.β + e.γ < e.α := e.admissible.strict
  have hsum : pathβ e t + pathγ e t = (1 - t) * (anchorβ e + anchorγ e) + t * (e.β + e.γ) := by
    unfold pathβ pathγ; ring
  rw [hsum]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using h0
  · have hle : (1 - t) * (anchorβ e + anchorγ e) ≤ (1 - t) * e.α :=
      mul_le_mul_of_nonneg_left h0.le (sub_nonneg.mpr ht.2)
    have hlt : t * (e.β + e.γ) < t * e.α := mul_lt_mul_of_pos_left h1 ht0
    linarith

lemma patha_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < patha e t :=
  add_pos_of_pos_of_nonneg (pathA_pos e ht) (pathβ_nonneg e ht)

lemma pathb_pos {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < pathb e t :=
  add_pos_of_pos_of_nonneg (pathB_pos e ht) (pathγ_nonneg e ht)

lemma patha_add_pathb_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    patha e t + pathb e t < (n : ℝ) := by
  have hAB := pathA_add_pathB e t
  have hbg := pathβ_add_pathγ_lt e ht
  unfold patha pathb
  linarith

lemma patha_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    patha e t < (n : ℝ) := by
  linarith [patha_add_pathb_lt_n e ht, pathb_pos e ht]

lemma pathb_lt_n {n : ℕ} (e : Exponents n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathb e t < (n : ℝ) := by
  linarith [patha_add_pathb_lt_n e ht, patha_pos e ht]

def pathExponents {n : ℕ} (e : Exponents n) (s : Segment) : Exponents n where
  α := e.α
  β := pathβ e s.1
  γ := pathγ e s.1
  p := (n : ℝ) / ((n : ℝ) - patha e s.1)
  r := (n : ℝ) / ((n : ℝ) - pathb e s.1)
  admissible := by
    have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
    have ha0 : 0 < patha e s.1 := patha_pos e s.2
    have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
    have ha_lt : patha e s.1 < n := patha_lt_n e s.2
    have hb_lt : pathb e s.1 < n := pathb_lt_n e s.2
    have hna : 0 < (n : ℝ) - patha e s.1 := sub_pos.mpr ha_lt
    have hnb : 0 < (n : ℝ) - pathb e s.1 := sub_pos.mpr hb_lt
    have hAB : pathA e s.1 + pathB e s.1 = (n : ℝ) - e.α := pathA_add_pathB e s.1
    refine ⟨e.admissible.dim, e.admissible.order, e.admissible.subdim,
      pathβ_nonneg e s.2, pathγ_nonneg e s.2, pathβ_add_pathγ_lt e s.2, ?_, ?_, ?_⟩
    · have h1 : 1 / ((n : ℝ) / ((n : ℝ) - patha e s.1)) = ((n : ℝ) - patha e s.1) / n := by
        field_simp [hn.ne', hna.ne']
      have h2 : 1 / ((n : ℝ) / ((n : ℝ) - pathb e s.1)) = ((n : ℝ) - pathb e s.1) / n := by
        field_simp [hn.ne', hnb.ne']
      rw [h1, h2]
      have hsum : pathβ e s.1 + pathγ e s.1 + (n : ℝ) - e.α = patha e s.1 + pathb e s.1 := by
        unfold patha pathb; linarith
      rw [hsum]
      field_simp [hn.ne']
      ring
    · have hp_conj : ((n : ℝ) / ((n : ℝ) - patha e s.1)) / (((n : ℝ) / ((n : ℝ) - patha e s.1)) - 1) =
          (n : ℝ) / patha e s.1 := by
        field_simp [hna.ne', ha0.ne']; ring
      rw [hp_conj]
      have hdiv : (n : ℝ) / ((n : ℝ) / patha e s.1) = patha e s.1 := by
        field_simp [hn.ne', ha0.ne']
      rw [hdiv]
      unfold patha
      linarith [pathA_pos e s.2]
    · have hr_conj : ((n : ℝ) / ((n : ℝ) - pathb e s.1)) / (((n : ℝ) / ((n : ℝ) - pathb e s.1)) - 1) =
          (n : ℝ) / pathb e s.1 := by
        field_simp [hnb.ne', hb0.ne']; ring
      rw [hr_conj]
      have hdiv : (n : ℝ) / ((n : ℝ) / pathb e s.1) = pathb e s.1 := by
        field_simp [hn.ne', hb0.ne']
      rw [hdiv]
      unfold pathb
      linarith [pathB_pos e s.2]

theorem pathExponents_P {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).P = pathP e s.1 := by
  have ha0 : 0 < patha e s.1 := patha_pos e s.2
  have hna : 0 < (n : ℝ) - patha e s.1 := sub_pos.mpr (patha_lt_n e s.2)
  unfold Exponents.P pathExponents pathP
  dsimp only
  field_simp [ha0.ne', hna.ne']; ring

theorem pathExponents_Q {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).Q = pathQ e s.1 := by
  have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
  have hnb : 0 < (n : ℝ) - pathb e s.1 := sub_pos.mpr (pathb_lt_n e s.2)
  unfold Exponents.Q pathExponents pathQ
  dsimp only
  field_simp [hb0.ne', hnb.ne']; ring

theorem pathExponents_a {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).a = patha e s.1 := by
  have ha0 : 0 < patha e s.1 := patha_pos e s.2
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  unfold Exponents.a
  rw [pathExponents_P]
  unfold pathP
  field_simp [ha0.ne', hn.ne']; ring

theorem pathExponents_b {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).b = pathb e s.1 := by
  have hb0 : 0 < pathb e s.1 := pathb_pos e s.2
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos e
  unfold Exponents.b
  rw [pathExponents_Q]
  unfold pathQ
  field_simp [hb0.ne', hn.ne']; ring

theorem pathExponents_A {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).a - (pathExponents e s).β = pathA e s.1 := by
  rw [pathExponents_a]; change (pathA e s.1 + pathβ e s.1) - pathβ e s.1 = _; ring

theorem pathExponents_B {n : ℕ} (e : Exponents n) (s : Segment) :
    (pathExponents e s).b - (pathExponents e s).γ = pathB e s.1 := by
  rw [pathExponents_b]; change (pathB e s.1 + pathγ e s.1) - pathγ e s.1 = _; ring

theorem cylOfExponents_pathExponents {n : ℕ} (e : Exponents n) (s : Segment) :
    cylOfExponents (pathExponents e s) = pathCylinder e s.1 := by
  unfold cylOfExponents pathCylinder
  congr 1
  · exact pathExponents_A e s
  · exact pathExponents_B e s
  · exact pathExponents_P e s
  · exact pathExponents_Q e s
  · rw [pathExponents_A, pathExponents_B]; rfl

theorem pathExponents_unweighted {n : ℕ} (e : Exponents n) (hβ : e.β = 0) (hγ : e.γ = 0) (s : Segment) :
    (pathExponents e s).β = 0 ∧ (pathExponents e s).γ = 0 := by
  obtain ⟨h1, h2⟩ := anchor_weights_zero e hβ hγ
  constructor <;> simp [pathExponents, pathβ, pathγ, h1, h2, hβ, hγ]

theorem pathCylinder_contDiffAt {n : ℕ} (e : Exponents n) (s : Segment) :
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).A) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).B) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).P) s.1 ∧
    ContDiffAt ℝ 1 (fun t => (pathCylinder e t).Q) s.1 := by
  have hA : ContDiffAt ℝ 1 (pathA e) s.1 := by unfold pathA; fun_prop
  have hB : ContDiffAt ℝ 1 (pathB e) s.1 := by unfold pathB; fun_prop
  have hβ : ContDiffAt ℝ 1 (pathβ e) s.1 := by unfold pathβ; fun_prop
  have hγ : ContDiffAt ℝ 1 (pathγ e) s.1 := by unfold pathγ; fun_prop
  have ha : ContDiffAt ℝ 1 (patha e) s.1 := hA.add hβ
  have hb : ContDiffAt ℝ 1 (pathb e) s.1 := hB.add hγ
  have hP : ContDiffAt ℝ 1 (pathP e) s.1 :=
    (contDiffAt_const.div ha (patha_pos e s.2).ne').sub contDiffAt_const
  have hQ : ContDiffAt ℝ 1 (pathQ e) s.1 :=
    (contDiffAt_const.div hb (pathb_pos e s.2).ne').sub contDiffAt_const
  exact ⟨hA, hB, hP, hQ⟩

theorem pathCylinder_continuous_params {n : ℕ} (e : Exponents n) :
    Continuous (fun s : Segment => (pathCylinder e s.1).A) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).B) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).P) ∧
    Continuous (fun s : Segment => (pathCylinder e s.1).Q) := by
  refine ⟨continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_,
    continuous_iff_continuousAt.mpr fun s => ?_⟩
  · exact (pathCylinder_contDiffAt e s).1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.2.1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (pathCylinder_contDiffAt e s).2.2.2.continuousAt.comp continuous_subtype_val.continuousAt

end ContinuationSegment

section PolarAndFiber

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
  ·
    rw [SecantSpectrum.haar_symm he, h1 s t hts]
    have habs : |t - s| = s - t := by rw [abs_of_neg (sub_neg.mpr hts)]; ring
    have hmax1 : max (t - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hts.le)
    have hmax2 : max (-(t - s)) 0 = s - t := by
      rw [max_eq_left (by linarith)]; ring
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination s * hAB
  ·
    rw [h1 t s hst]
    have habs : |t - s| = t - s := abs_of_pos (sub_pos.mpr hst)
    have hmax1 : max (t - s) 0 = t - s := max_eq_left (sub_nonneg.mpr hst.le)
    have hmax2 : max (-(t - s)) 0 = 0 := max_eq_right (by linarith)
    rw [habs, hmax1, hmax2, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    linear_combination t * hAB

lemma surface_real_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume : Measure (Space n)).toSphere.real univ :=
  SecantSpectrum.surface_pos hn

theorem cylOfExponents_kernels {n : ℕ} (E : Exponents n) :
    let p := cylOfExponents E
    let ω := (volume : Measure (Space n)).toSphere.real univ
    TailsAndChart.Kernel p.B ω p.G ∧ TailsAndChart.Kernel p.A ω (TailsAndChart.rev p.G) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have hG_int : Integrable (cylOfExponents E).G :=
    TailsAndChart.spherical_subcritical he hl hln hid.A_pos hid.B_pos
  refine TailsAndChart.spherical_kernel (σ := (volume : Measure (Space n)).toSphere)
    (y := fun v : Metric.sphere (0 : Space n) 1 => (v : Space n))
    hid.A_pos hid.B_pos hl he (fun v => by simp)
    (fun r => Continuous.measurable (by fun_prop))
    (surface_real_univ_pos hn) hG_int fun z _ => ?_
  unfold TailsAndChart.shape cylOfExponents MovingPlanes.sphericalLag MovingPlanes.angularMass
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  have h0 : (E.b - E.γ) * max z 0 + (E.a - E.β) * max (-z) 0 +
      (-(E.b - E.γ) * max z 0 - (E.a - E.β) * max (-z) 0) = 0 := by ring
  rw [h0, Real.exp_zero, one_mul]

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

theorem fiber_regular_and_energy {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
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
  let p := cylOfExponents E
  obtain ⟨k, j⟩ := cylOfExponents_kernels E
  obtain ⟨hc, hf, hv, hbot1, hbot2⟩ := hx
  have hx1_pos : ∀ t, 0 < x.1 t := hf.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hv.pos
  let a := TailsAndChart.frozen p
  have ha := TailsAndChart.compatible_frozen (p := p) hid.A_pos hid.B_pos hP hPQ
  obtain ⟨z, hz, _⟩ := TailsAndChart.physical_lift k j hf hv hbot1 hbot2 hP hQ hPQ ha hc.1
  obtain ⟨δ, hδ, hball⟩ := TailsAndChart.positive_coordinates k j hf hv hbot1 hbot2 hP hQ hPQ ha hc.1
  let v := TailsAndChart.inverseCoord a p (TailsAndChart.fields x)
  have hv_pos : ∀ t : EReal, δ < v.1.1 t ∧ δ < v.1.2 t := fun t =>
    hball _ (Metric.mem_ball_self hδ) t
  have hfwd : TailsAndChart.forward a p v = TailsAndChart.fields x :=
    (TailsAndChart.centered_lift (C := fun _ : Unit => p) (r := ()) (a := a) hc ⟨z, hz⟩).2
  have hsep := TailsAndChart.spherical_separated (p := p) he hl hid.A_pos hid.B_pos (fun _ _ => rfl)
  have hv_eq : TailsAndChart.forward a p v = TailsAndChart.T p 0 (TailsAndChart.forward a p v) := by
    rw [hfwd]; exact hc.1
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

  have heq1 : ∀ t, x.1 t = ∫ y, p.G (t - y) * x.2 y ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields] at h
    change x.1 t = ∫ z, p.G z * x.2 (t - z) ^ E.Q at h
    rw [h, ← integral_sub_left_eq_self (fun z => p.G z * x.2 (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have heq2 : ∀ y, x.2 y = ∫ t, p.G (t - y) * x.1 t ^ E.P := fun y => by
    have h := congrFun (congrArg Prod.snd hc.1) y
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

def physicalPairOfFields {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) : Pair n :=
  (fun y => Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖,
   fun y => Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) ‖y‖)

def optimizerOfFields {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) : Pair n :=
  let U := (physicalPairOfFields E x).1
  let V := (physicalPairOfFields E x).2
  let E_tot := ∫ z, U z ^ (E.P + 1)
  (fun z => E_tot ^ (-(1 / E.p)) * U z ^ E.P,
   fun z => E_tot ^ (-(1 / E.r)) * V z ^ E.Q)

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

theorem solves_of_fiber {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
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
  obtain ⟨hreg1, hreg2, _, _, hint1, hint2, _, _⟩ := fiber_regular_and_energy E hx
  obtain ⟨hc, hf, hv, _, _⟩ := hx
  let z := physicalPairOfFields E x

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

  have hconv1 : ∀ t, x.1 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) (t - s) * x.2 s ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hc.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields, cylOfExponents] at h
    rw [h, ← integral_sub_left_eq_self (fun w => MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ)
      (SecantSpectrum.standardPole n) w * x.2 (t - w) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]
  have hconv2 : ∀ t, x.2 t = ∫ s, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
      (SecantSpectrum.standardPole n) (t - s) * x.1 s ^ E.P := fun t => by
    have h := congrFun (congrArg Prod.snd hc.1) t
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields, cylOfExponents] at h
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

def FiberDecreasing {n : ℕ} (E : Exponents n) : Prop :=
  ∀ x ∈ TailsAndChart.fiber (cylOfExponents E),
    StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
    StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)

def UnweightedCentering {n : ℕ} (E : Exponents n) : Prop :=
  ∀ {z : Pair n}, E.solves z →
    ∃ (x₀ : Space n) (U V : Space n → ℝ),
      (fun x => z.1 (x + x₀)) =ᵐ[volume] U ∧ (fun x => z.2 (x + x₀)) =ᵐ[volume] V ∧
      MovingPlanes.Regular U ∧ MovingPlanes.Regular V ∧
      MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.Q U V ∧ MovingPlanes.Row ((n : ℝ) - E.α) 0 0 E.P V U ∧
      MovingPlanes.RadialStrict U ∧ MovingPlanes.RadialStrict V

theorem fiberDecreasing_of_unweightedCentering {n : ℕ} (E : Exponents n)
    (hβ : E.β = 0) (hγ : E.γ = 0) (hc : UnweightedCentering E) :
    FiberDecreasing E := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  intro x hx
  obtain ⟨hsol, hReg1, hReg2, _, _⟩ := solves_of_fiber E hx
  obtain ⟨x₀, U, V, hU_ae, hV_ae, hRU, hRV, _, _, hSU, hSV⟩ := hc hsol

  let O : Set (Space n) := ({(0 : Space n), -x₀} : Set (Space n))ᶜ
  have hO_open : IsOpen O := ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hcont_z1 : ContinuousOn (fun y => (physicalPairOfFields E x).1 (y + x₀)) O := by
    intro y hy
    have hy' : y + x₀ ≠ 0 := by
      intro h0; exact hy (Or.inr (eq_neg_of_add_eq_zero_left h0))
    exact ((hReg1.cont _ hy').comp (f := fun z => z + x₀) (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have hcont_z2 : ContinuousOn (fun y => (physicalPairOfFields E x).2 (y + x₀)) O := by
    intro y hy
    have hy' : y + x₀ ≠ 0 := by
      intro h0; exact hy (Or.inr (eq_neg_of_add_eq_zero_left h0))
    exact ((hReg2.cont _ hy').comp (f := fun z => z + x₀) (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have hcont_U : ContinuousOn U O := fun y hy =>
    (hRU.cont y (fun h0 => hy (Or.inl h0))).continuousWithinAt
  have hcont_V : ContinuousOn V O := fun y hy =>
    (hRV.cont y (fun h0 => hy (Or.inl h0))).continuousWithinAt
  have heqU : EqOn (fun y => (physicalPairOfFields E x).1 (y + x₀)) U O :=
    Measure.eqOn_open_of_ae_eq hU_ae.restrict hO_open hcont_z1 hcont_U
  have heqV : EqOn (fun y => (physicalPairOfFields E x).2 (y + x₀)) V O :=
    Measure.eqOn_open_of_ae_eq hV_ae.restrict hO_open hcont_z2 hcont_V
  have hx0 : x₀ = 0 := by
    by_contra hne
    have hnx0 : 0 < ‖x₀‖ := norm_pos_iff.mpr hne
    let y₁ : Space n := (-(1 / 2 : ℝ)) • x₀
    let y₂ : Space n := (-(3 / 2 : ℝ)) • x₀
    have h1 : y₁ + x₀ = (1 / 2 : ℝ) • x₀ := by dsimp only [y₁]; module
    have h2 : y₂ + x₀ = (-(1 / 2 : ℝ)) • x₀ := by dsimp only [y₂]; module
    have hy1_O : y₁ ∈ O := by
      rintro (h0 | hneg)
      · have := congrArg norm h0
        simp only [y₁, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          norm_zero] at this
        linarith
      · have hsub : (1 / 2 : ℝ) • x₀ = 0 := by
          have := congrArg (· + x₀) hneg
          simp only [neg_add_cancel] at this
          rw [h1] at this
          exact this
        have := congrArg norm hsub
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), norm_zero] at this
        linarith
    have hy2_O : y₂ ∈ O := by
      rintro (h0 | hneg)
      · have := congrArg norm h0
        simp only [y₂, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          norm_zero] at this
        linarith
      · have hsub : (-(1 / 2 : ℝ)) • x₀ = 0 := by
          have := congrArg (· + x₀) hneg
          simp only [neg_add_cancel] at this
          rw [h2] at this
          exact this
        have := congrArg norm hsub
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          norm_zero] at this
        linarith
    have hnorm_eq : ‖y₁ + x₀‖ = ‖y₂ + x₀‖ := by
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    have hUeq : U y₁ = U y₂ := by
      rw [← heqU hy1_O, ← heqU hy2_O]
      simp only [physicalPairOfFields, hnorm_eq]
    have hlt : ‖y₁‖ < ‖y₂‖ := by
      simp only [y₁, y₂, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    exact (hSU.2 y₁ y₂ (fun h0 => hy1_O (Or.inl h0)) hlt).ne' hUeq

  subst hx0
  have h1 := (MovingPlanes.radial_fields he hRU.pos hSU).1
  have h2 := (MovingPlanes.radial_fields he hRV.pos hSV).1
  have hu1 : EqOn (SecantSpectrum.unroll (E.a - E.β) x.1) (MovingPlanes.ray (SecantSpectrum.standardPole n) U) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hmemO : r • SecantSpectrum.standardPole n ∈ O := by simp [O, hre]
    have h := heqU hmemO
    simp only [add_zero, physicalPairOfFields, Secant.physical, Secant.factor, hβ, neg_zero,
      Real.rpow_zero, one_mul, norm_smul, he, Real.norm_of_nonneg hr.le, mul_one] at h
    rw [hβ]
    exact h
  have hu2 : EqOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (MovingPlanes.ray (SecantSpectrum.standardPole n) V) (Ioi 0) := by
    intro r hr
    have hre : r • SecantSpectrum.standardPole n ≠ 0 := by
      intro h0
      have hnm := congrArg norm h0
      rw [norm_smul, he, Real.norm_of_nonneg hr.le, mul_one, norm_zero] at hnm
      exact hr.ne' hnm
    have hmemO : r • SecantSpectrum.standardPole n ∈ O := by simp [O, hre]
    have h := heqV hmemO
    simp only [add_zero, physicalPairOfFields, Secant.physical, Secant.factor, hγ, neg_zero,
      Real.rpow_zero, one_mul, norm_smul, he, Real.norm_of_nonneg hr.le, mul_one] at h
    rw [hγ]
    exact h
  exact ⟨h1.congr hu1.symm, h2.congr hu2.symm⟩

end PolarAndFiber

section RadialDataAndUnitary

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

def fiberKernel {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) (r s : ℝ) : ℝ :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  if 0 < r ∧ 0 < s then
    M * (SecantSpectrum.standardKernel E).K r s /
      (SecantSpectrum.unroll (E.a - E.β) x.1 r * SecantSpectrum.unroll (E.b - E.γ) x.2 s)
  else 0

lemma fiberKernel_exp {n : ℕ} (E : Exponents n) (x : TailsAndChart.Fields) {t y : ℝ} (hne : t ≠ y) :
    fiberKernel E x (Real.exp t) (Real.exp y) =
      (∫ s, x.1 s ^ (E.P + 1)) * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := (Riesz.steinWeiss E.admissible).sumAB
  unfold fiberKernel SecantSpectrum.unroll cylOfExponents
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
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) (r s : ℝ) :
    0 ≤ fiberKernel E x r s := by
  obtain ⟨_, _, _, _, _, _, hM, _⟩ := fiber_regular_and_energy E hx
  have ⟨_, hf, hv, _, _⟩ := hx
  unfold fiberKernel
  split_ifs with h
  · refine div_nonneg (mul_nonneg hM.le ?_) (mul_pos (mul_pos (Real.exp_pos _) (hf.pos _)) (mul_pos (Real.exp_pos _) (hv.pos _))).le
    exact integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

lemma fiberKernel_law {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    Hardy.Law (TailsAndChart.firstMarginal x.1 E.P M)
      (TailsAndChart.firstMarginal x.2 E.Q M) (fiberKernel E x) := by
  intro M
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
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
    have heq1 : x.1 t = ∫ y, (cylOfExponents E).G (t - y) * x.2 y ^ E.Q := by
      have h := congrFun (congrArg Prod.fst hc.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    have hrow_int : Integrable (fun y => (cylOfExponents E).G (t - y) * x.2 y ^ E.Q) volume :=
      Integrable.of_integral_ne_zero (heq1.symm.trans_ne (hx1_pos t).ne')
    have hprod_ae : (fun y : ℝ => (w₂ y).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun y : ℝ => (x.1 t)⁻¹ * ((cylOfExponents E).G (t - y) * x.2 y ^ E.Q) := by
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
    have heq2 : x.2 y = ∫ t, (cylOfExponents E).G (t - y) * x.1 t ^ E.P := by
      have h := congrFun (congrArg Prod.snd hc.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (cylOfExponents E).G z * x.1 (y + z) ^ E.P at h
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (y + z) ^ E.P) y]
      simp_rw [add_sub_cancel]
    have hcol_int : Integrable (fun t => (cylOfExponents E).G (t - y) * x.1 t ^ E.P) volume :=
      Integrable.of_integral_ne_zero (heq2.symm.trans_ne (hx2_pos y).ne')
    have hprod_ae : (fun t : ℝ => (w₁ t).toReal • fiberKernel E x (Real.exp t) (Real.exp y)) =ᵐ[volume]
        fun t : ℝ => (x.2 y)⁻¹ * ((cylOfExponents E).G (t - y) * x.1 t ^ E.P) := by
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

lemma fiberKernel_bilinear {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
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
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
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

  have hform_eq : ω * ENNReal.ofReal M * ∫⁻ r, ∫⁻ s, ‖fiberKernel E x r s‖ₑ * h' r * k' s ∂ν ∂μ =
      HlsLean.SteinWeiss.form volume (HlsLean.SteinWeiss.kernel (Module.finrank ℝ (Space n)) E.α E.β E.γ) F G := by
    rw [hdim]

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

      dsimp only [outer]
      rw [hinner t, ENNReal.ofReal_rpow_of_pos ht, ← Real.exp_mul]
      have hexp_u : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) = Real.exp (-E.a * t) * x.1 t := by
        simpa only [U, physicalPairOfFields, norm_smul, he, Real.norm_of_nonneg ht.le, mul_one] using hU_exp t
      rw [hexp_u, Real.mul_rpow (Real.exp_pos _).le (hx1_pos t).le, ← Real.exp_mul]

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

lemma fiberKernel_triangles : ∀ {n : ℕ} (E : Exponents n) (_ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (_hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (_hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
             StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)),
    Nonempty (Triangles (fiberKernel E x))
  | 0, E, _, _, _, _ => by
      have hn : 1 ≤ (0 : ℕ) := by exact_mod_cast E.admissible.dim
      omega
  | 1, E, _, x, hx, hdec => by
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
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
      have hM_pos : 0 < ∫ t, x.1 t ^ (E.P + 1) := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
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
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let M := ∫ t, x.1 t ^ (E.P + 1)
    let hfe := fiber_regular_and_energy E hx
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

noncomputable def radialOfFiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Global.RadialData :=
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hfe := fiber_regular_and_energy E hx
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

def radialLaw_of_fiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    TailsAndChart.RadialLaw (radialOfFiber E ho hx hdec) (cylOfExponents E) (TailsAndChart.fields x) where
  M := ∫ t, x.1 t ^ (E.P + 1)
  pos := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  left := rfl
  right := rfl
  kernel := fun _ _ hne => fiberKernel_exp E x hne

noncomputable def expPullEquiv (μ₀ : Measure ℝ) :
    Riesz.L2 (Measure.map Real.exp μ₀) ≃ₗᵢ[ℝ] Riesz.L2 μ₀ := by
  have he : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
  have hl : MeasurePreserving Real.log (Measure.map Real.exp μ₀) μ₀ := by
    refine ⟨Real.measurable_log, ?_⟩
    rw [Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ Real.exp = id from funext Real.log_exp, Measure.map_id]
  let i : Riesz.L2 (Measure.map Real.exp μ₀) →ₗᵢ[ℝ] Riesz.L2 μ₀ :=
    Lp.compMeasurePreservingₗᵢ ℝ _ he
  have hi : Function.Surjective i := fun f => by
    refine ⟨Lp.compMeasurePreserving _ hl f, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ hl f) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hl)] with t ht ht'
    exact ht.trans (ht'.trans (congrArg f (Real.log_exp t)))
  exact LinearIsometryEquiv.ofSurjective i hi

lemma expPullEquiv_ae (μ₀ : Measure ℝ) (f : Riesz.L2 (Measure.map Real.exp μ₀)) :
    (expPullEquiv μ₀ f : ℝ → ℝ) =ᵐ[μ₀] fun t => f (Real.exp t) :=
  Lp.coeFn_compMeasurePreserving f ⟨Real.measurable_exp, rfl⟩

theorem representsGen_expPull_conj {μ₀ ν₀ : Measure ℝ}
    {C : Riesz.L2 (Measure.map Real.exp ν₀) →L[ℝ] Riesz.L2 (Measure.map Real.exp μ₀)}
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K)) (hC : Riesz.Represents C K) :
    Compactness.RepresentsGen
      ((Compactness.isoCLM (expPullEquiv μ₀)).comp (C.comp (Compactness.isoCLM (expPullEquiv ν₀).symm)))
      (fun t y => K (Real.exp t) (Real.exp y)) := by
  have heμ : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
  have heν : MeasurePreserving Real.exp ν₀ (Measure.map Real.exp ν₀) := ⟨Real.measurable_exp, rfl⟩
  intro g
  let g_rad : Riesz.L2 (Measure.map Real.exp ν₀) := (expPullEquiv ν₀).symm g
  have hg_ae : (fun y : ℝ => g_rad (Real.exp y)) =ᵐ[ν₀] g := by
    have h := expPullEquiv_ae ν₀ g_rad
    simpa only [g_rad, LinearIsometryEquiv.apply_symm_apply] using h.symm
  have hrep := heμ.quasiMeasurePreserving.ae (hC g_rad)
  have hU := expPullEquiv_ae μ₀ (C g_rad)
  filter_upwards [hrep, hU] with t ⟨hint, heq⟩ hUt
  have hKm : Measurable (fun s => K (Real.exp t) s) := hK.comp (measurable_const.prodMk measurable_id)
  have hprod_m : AEStronglyMeasurable (fun s => K (Real.exp t) s * g_rad s) (Measure.map Real.exp ν₀) :=
    hKm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g_rad)
  have hint_comp : Integrable (fun y => K (Real.exp t) (Real.exp y) * g_rad (Real.exp y)) ν₀ :=
    (integrable_map_measure hprod_m Real.measurable_exp.aemeasurable).mp hint
  have hint_g : Integrable (fun y => K (Real.exp t) (Real.exp y) * g y) ν₀ :=
    hint_comp.congr (hg_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  refine ⟨hint_g, ?_⟩
  simp only [ContinuousLinearMap.comp_apply, Compactness.isoCLM_apply]
  rw [hUt, heq, integral_map Real.measurable_exp.aemeasurable hprod_m]
  exact integral_congr_ae (hg_ae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])

noncomputable def logWeightEquiv {u : C₀(ℝ, ℝ)} {P M : ℝ}
    (hu_pos : ∀ t, 0 < u t) (hM : 0 < M) :
    Riesz.L2 (TailsAndChart.firstMarginal u P M) ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (expPullEquiv (volume.withDensity fun t => ENNReal.ofReal (TailsAndChart.power (P + 1) u t / M))).trans
    (Compactness.lpWeightEquiv (base := volume)
      ((u.continuous.measurable.pow_const (P + 1)).div_const M)
      (fun t => div_pos (Real.rpow_pos_of_pos (hu_pos t) _) hM))

private noncomputable def logConjOfFiber {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U_iso := logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V_iso := logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  (Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm))

theorem representsGen_radialOfFiber_logConj {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Compactness.RepresentsGen (logConjOfFiber E ho hx hdec)
      (fun t y => x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2)) := by
  unfold logConjOfFiber
  dsimp only
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U_iso := logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V_iso := logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  change Compactness.RepresentsGen
    ((Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm))) _
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  let w₁ : ℝ → ℝ := fun t => TailsAndChart.power (E.P + 1) x.1 t / M
  let w₂ : ℝ → ℝ := fun y => TailsAndChart.power (E.Q + 1) x.2 y / M
  have hw₁_m : Measurable w₁ := (x.1.continuous.measurable.pow_const (E.P + 1)).div_const M
  have hw₂_m : Measurable w₂ := (x.2.continuous.measurable.pow_const (E.Q + 1)).div_const M
  have hw₁_pos : ∀ t, 0 < w₁ t := fun t => div_pos (Real.rpow_pos_of_pos (hx1_pos t) _) hM
  have hw₂_pos : ∀ y, 0 < w₂ y := fun y => div_pos (Real.rpow_pos_of_pos (hx2_pos y) _) hM
  have h1 := representsGen_expPull_conj (μ₀ := volume.withDensity fun t => ENNReal.ofReal (w₁ t))
    (ν₀ := volume.withDensity fun y => ENNReal.ofReal (w₂ y)) D.measurable D.reprC
  have h2 := Compactness.representsGen_lpWeightEquiv_conj (base₁ := volume) (base₂ := volume)
    hw₁_m hw₁_pos hw₂_m hw₂_pos h1

  have hclm_eq : (Compactness.isoCLM U_iso).comp (D.C.comp (Compactness.isoCLM V_iso.symm)) =
      (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₁_m hw₁_pos)).comp
        (((Compactness.isoCLM (expPullEquiv _)).comp
          (D.C.comp (Compactness.isoCLM (expPullEquiv _).symm))).comp
          (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₂_m hw₂_pos).symm)) := by
    ext g; rfl
  rw [hclm_eq]
  intro g
  filter_upwards [h2 g] with t ⟨hint, heq⟩
  have hker_ae : (fun y : ℝ => Real.sqrt (w₁ t) * D.K (Real.exp t) (Real.exp y) * Real.sqrt (w₂ y) * g y) =ᵐ[volume]
      fun y : ℝ => x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2) * g y := by
    filter_upwards [volume.ae_ne t] with y hyt
    congr 1
    change Real.sqrt (w₁ t) * fiberKernel E x (Real.exp t) (Real.exp y) * Real.sqrt (w₂ y) = _
    rw [fiberKernel_exp E x (ne_comm.mp hyt)]
    have hs1 : Real.sqrt (w₁ t) = x.1 t ^ ((E.P + 1) / 2) / Real.sqrt M := by
      dsimp only [w₁, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx1_pos t) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx1_pos t).le, mul_one_div]
    have hs2 : Real.sqrt (w₂ y) = x.2 y ^ ((E.Q + 1) / 2) / Real.sqrt M := by
      dsimp only [w₂, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx2_pos y) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx2_pos y).le, mul_one_div]
    have hdiv1 : x.1 t ^ ((E.P + 1) / 2) / x.1 t = x.1 t ^ ((E.P - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx1_pos t).ne']; congr 1; ring
    have hdiv2 : x.2 y ^ ((E.Q + 1) / 2) / x.2 y = x.2 y ^ ((E.Q - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx2_pos y).ne']; congr 1; ring
    rw [hs1, hs2]
    have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    calc x.1 t ^ ((E.P + 1) / 2) / Real.sqrt M *
            (M * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) *
            (x.2 y ^ ((E.Q + 1) / 2) / Real.sqrt M)
        = (M / (Real.sqrt M * Real.sqrt M)) * (x.1 t ^ ((E.P + 1) / 2) / x.1 t) *
            (cylOfExponents E).G (t - y) * (x.2 y ^ ((E.Q + 1) / 2) / x.2 y) := by ring
      _ = x.1 t ^ ((E.P - 1) / 2) * (cylOfExponents E).G (t - y) * x.2 y ^ ((E.Q - 1) / 2) := by
            rw [hsqM, div_self hM.ne', one_mul, hdiv1, hdiv2]
  exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩

end RadialDataAndUnitary

section ContinuityAndCompactness

lemma angularMass_bounds {n : ℕ} {e : Space n} (he : ‖e‖ = 1) {l r : ℝ}
    (hl : 0 < l) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) ≤
      MovingPlanes.angularMass l e r ∧
    MovingPlanes.angularMass l e r ≤
      (volume : Measure (Space n)).toSphere.real univ * (1 - r) ^ (-l) := by
  unfold MovingPlanes.angularMass
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hm : Measurable (fun θ : Metric.sphere (0 : Space n) 1 => ‖e - r • (θ : Space n)‖ ^ (-l)) := by
    have hm0 : Measurable (fun θ : Metric.sphere (0 : Space n) 1 => e - r • (θ : Space n)) := by fun_prop
    exact (hm0.norm).pow_const (-l)
  have hpt : ∀ θ : Metric.sphere (0 : Space n) 1,
      (2 : ℝ) ^ (-l) ≤ ‖e - r • (θ : Space n)‖ ^ (-l) ∧
      ‖e - r • (θ : Space n)‖ ^ (-l) ≤ (1 - r) ^ (-l) := fun θ => by
    have hlow : 1 - r ≤ ‖e - r • (θ : Space n)‖ := by
      have h1 := norm_sub_norm_le e (r • (θ : Space n))
      rw [he, norm_smul, mem_sphere_zero_iff_norm.mp θ.2, Real.norm_of_nonneg hr0, mul_one] at h1
      exact h1
    have hpos : 0 < ‖e - r • (θ : Space n)‖ := h1r.trans_le hlow
    have hup : ‖e - r • (θ : Space n)‖ ≤ 2 := by
      calc ‖e - r • (θ : Space n)‖ ≤ ‖e‖ + ‖r • (θ : Space n)‖ := norm_sub_le _ _
        _ = 1 + r := by rw [he, norm_smul, mem_sphere_zero_iff_norm.mp θ.2, Real.norm_of_nonneg hr0, mul_one]
        _ ≤ 2 := by linarith
    exact ⟨Real.rpow_le_rpow_of_nonpos hpos hup (neg_nonpos.mpr hl.le),
      Real.rpow_le_rpow_of_nonpos h1r hlow (neg_nonpos.mpr hl.le)⟩
  have hi : Integrable (fun θ : Metric.sphere (0 : Space n) 1 => ‖e - r • (θ : Space n)‖ ^ (-l))
      (volume : Measure (Space n)).toSphere := by
    refine Integrable.of_bound hm.aestronglyMeasurable ((1 - r) ^ (-l)) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (hpt θ).2
  have hc1 : (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) =
      ∫ _ : Metric.sphere (0 : Space n) 1, (2 : ℝ) ^ (-l) ∂(volume : Measure (Space n)).toSphere := by
    rw [integral_const, smul_eq_mul]
  have hc2 : (volume : Measure (Space n)).toSphere.real univ * (1 - r) ^ (-l) =
      ∫ _ : Metric.sphere (0 : Space n) 1, (1 - r) ^ (-l) ∂(volume : Measure (Space n)).toSphere := by
    rw [integral_const, smul_eq_mul]
  exact ⟨by rw [hc1]; exact integral_mono (integrable_const _) hi (fun θ => (hpt θ).1),
    by rw [hc2]; exact integral_mono hi (integrable_const _) (fun θ => (hpt θ).2)⟩

lemma sphericalLag_mono_params {n : ℕ} {l A₁ B₁ A₂ B₂ : ℝ} {e : Space n}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (w : ℝ) :
    MovingPlanes.sphericalLag l A₂ B₂ e w ≤ MovingPlanes.sphericalLag l A₁ B₁ e w := by
  unfold MovingPlanes.sphericalLag
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : B₁ * max w 0 ≤ B₂ * max w 0 := mul_le_mul_of_nonneg_right hB (le_max_right _ _)
  have h2 : A₁ * max (-w) 0 ≤ A₂ * max (-w) 0 := mul_le_mul_of_nonneg_right hA (le_max_right _ _)
  linarith

lemma sphericalLag_tilted {n : ℕ} (l A B θ : ℝ) (e : Space n) (w : ℝ) :
    MovingPlanes.sphericalLag l A B e w * Real.exp (θ * (B * max w 0 + A * max (-w) 0)) =
      MovingPlanes.sphericalLag l ((1 - θ) * A) ((1 - θ) * B) e w := by
  unfold MovingPlanes.sphericalLag
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

lemma sphericalLag_rev {n : ℕ} (l A B : ℝ) (e : Space n) (w : ℝ) :
    TailsAndChart.rev (MovingPlanes.sphericalLag l A B e) w =
      MovingPlanes.sphericalLag l B A e w := by
  unfold TailsAndChart.rev MovingPlanes.sphericalLag
  rw [abs_neg, neg_neg]
  congr 2
  ring

lemma sphericalLag_pos_of_ne {n : ℕ} (hn : 1 ≤ n) {e : Space n} (he : ‖e‖ = 1)
    {l A B w : ℝ} (hl : 0 < l) (hw : w ≠ 0) :
    0 < MovingPlanes.sphericalLag l A B e w := by
  unfold MovingPlanes.sphericalLag
  have h1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw))
  have hang := (angularMass_bounds he hl (Real.exp_pos _).le h1).1
  have hlow : 0 < (volume : Measure (Space n)).toSphere.real univ * (2 : ℝ) ^ (-l) :=
    mul_pos (surface_real_univ_pos hn) (Real.rpow_pos_of_pos two_pos _)
  exact mul_pos (Real.exp_pos _) (hlow.trans_le hang)

lemma path_kernel_props {n : ℕ} (e : Exponents n) :
    let G := fun s : Segment => (pathCylinder e s.1).G
    (∀ s, ∀ᵐ w, 0 < G s w) ∧
    (∀ s₀, Tendsto (fun s : Segment => ∫ w, |G s w - G s₀ w|) (𝓝 s₀) (𝓝 0)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (s : Segment) (h : ℝ), |h| < δ → (∫ w, |G s (w + h) - G s w|) < ε) ∧
    (∃ J₂ : ℝ, ∀ s : Segment, Integrable (fun w => w ^ 2 * G s w) volume ∧ (∫ w, w ^ 2 * G s w) ≤ J₂) ∧
    (∃ IG_max : ℝ, 0 < IG_max ∧ ∀ s : Segment, (∫ w, G s w) ≤ IG_max) := by
  intro G
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n

  have hA0 : 0 < pathA e 0 := pathA_pos e (left_mem_Icc.mpr zero_le_one)
  have hA1 : 0 < pathA e 1 := pathA_pos e (right_mem_Icc.mpr zero_le_one)
  have hB0 : 0 < pathB e 0 := pathB_pos e (left_mem_Icc.mpr zero_le_one)
  have hB1 : 0 < pathB e 1 := pathB_pos e (right_mem_Icc.mpr zero_le_one)
  let A_min : ℝ := min (pathA e 0) (pathA e 1)
  let B_min : ℝ := min (pathB e 0) (pathB e 1)
  have hAmin_pos : 0 < A_min := lt_min hA0 hA1
  have hBmin_pos : 0 < B_min := lt_min hB0 hB1
  have hA_ge : ∀ s : Segment, A_min ≤ pathA e s.1 := fun s => by
    unfold pathA
    have h1 : (1 - s.1) * A_min ≤ (1 - s.1) * (l / 2) :=
      mul_le_mul_of_nonneg_left (by simp [A_min, pathA, l])
        (sub_nonneg.mpr s.2.2)
    have h2 : s.1 * A_min ≤ s.1 * (e.a - e.β) :=
      mul_le_mul_of_nonneg_left (by simp [A_min, pathA]) s.2.1
    linarith
  have hB_ge : ∀ s : Segment, B_min ≤ pathB e s.1 := fun s => by
    unfold pathB
    have h1 : (1 - s.1) * B_min ≤ (1 - s.1) * (l / 2) :=
      mul_le_mul_of_nonneg_left (by simp [B_min, pathB, l])
        (sub_nonneg.mpr s.2.2)
    have h2 : s.1 * B_min ≤ s.1 * (e.b - e.γ) :=
      mul_le_mul_of_nonneg_left (by simp [B_min, pathB]) s.2.1
    linarith
  let G_dom : ℝ → ℝ := MovingPlanes.sphericalLag l A_min B_min e₀
  have hGdom_int : Integrable G_dom volume :=
    TailsAndChart.spherical_subcritical he hl hln hAmin_pos hBmin_pos
  have hG_le_dom : ∀ (s : Segment) (w : ℝ), G s w ≤ G_dom w := fun s w =>
    sphericalLag_mono_params (hA_ge s) (hB_ge s) w
  have hG_nn : ∀ (s : Segment) (w : ℝ), 0 ≤ G s w := fun s w =>
    MovingPlanes.sphericalLag_nonneg _ _ _ _ w
  have hG_int : ∀ s : Segment, Integrable (G s) volume := fun s =>
    TailsAndChart.spherical_subcritical he hl hln (pathA_pos e s.2) (pathB_pos e s.2)

  have hpos : ∀ s, ∀ᵐ w, 0 < G s w := fun s =>
    (volume.ae_ne (0 : ℝ)).mono fun w hw => sphericalLag_pos_of_ne hn he hl hw

  have hcont : ∀ s₀, Tendsto (fun s : Segment => ∫ w, |G s w - G s₀ w|) (𝓝 s₀) (𝓝 0) := fun s₀ => by
    have h0 : (0 : ℝ) = ∫ _w : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun w => 2 * G_dom w)
      (Eventually.of_forall fun s => (continuous_abs.measurable.comp ((measurable_sphericalLag _ _ _ _).sub (measurable_sphericalLag _ _ _ _))).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun w => ?_)
      (hGdom_int.const_mul 2) ?_
    · rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 : |G s w - G s₀ w| ≤ G s w + G s₀ w := by
        calc |G s w - G s₀ w| ≤ |G s w| + |G s₀ w| := abs_sub _ _
          _ = G s w + G s₀ w := by rw [abs_of_nonneg (hG_nn s w), abs_of_nonneg (hG_nn s₀ w)]
      linarith [hG_le_dom s w, hG_le_dom s₀ w]
    · refine ae_of_all _ fun w => ?_
      have hcA := (pathCylinder_continuous_params e).1.continuousAt (x := s₀)
      have hcB := (pathCylinder_continuous_params e).2.1.continuousAt (x := s₀)
      have hcG : ContinuousAt (fun s : Segment => G s w) s₀ := by
        have hce : ContinuousAt (fun s : Segment =>
            Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0)) s₀ :=
          Real.continuous_exp.continuousAt.comp ((hcB.neg.mul continuousAt_const).sub (hcA.mul continuousAt_const))
        exact hce.mul continuousAt_const
      have hsub : ContinuousAt (fun s : Segment => |G s w - G s₀ w|) s₀ :=
        continuous_abs.continuousAt.comp (hcG.sub continuousAt_const)
      simpa only [sub_self, abs_zero] using hsub.tendsto

  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ (s : Segment) (h : ℝ), |h| < δ → (∫ w, |G s (w + h) - G s w|) < ε := by
    intro ε hε
    have : CompactSpace Segment := isCompact_iff_compactSpace.mp isCompact_Icc

    have hloc : ∀ s₀ : Segment, ∃ (U : Set Segment) (δ₀ : ℝ),
        IsOpen U ∧ s₀ ∈ U ∧ 0 < δ₀ ∧
        (∀ s ∈ U, (∫ w, |G s w - G s₀ w|) < ε / 3) ∧
        (∀ h : ℝ, |h| < δ₀ → (∫ w, |G s₀ (w + h) - G s₀ w|) < ε / 3) := fun s₀ => by
      obtain ⟨U, hU_sub, hU_open, hs₀_U⟩ := mem_nhds_iff.mp ((hcont s₀).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
      have htr := MovingPlanes.translate_kernel (hG_int s₀)
      obtain ⟨δ₀, hδ₀, htr_le⟩ := Metric.tendsto_nhds.mp htr (ε / 3) (by linarith) |> Metric.eventually_nhds_iff.mp
      refine ⟨U, δ₀, hU_open, hs₀_U, hδ₀, fun s hs => hU_sub hs, fun h hh => ?_⟩
      have h1 := htr_le (by simpa only [Real.dist_eq, sub_zero] using hh)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1
      simpa only [Real.norm_eq_abs] using h1
    choose U δ₀ hU_open hs₀_U hδ₀_pos hU_bd htr_bd using hloc
    obtain ⟨t_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open (fun s _ => mem_iUnion.mpr ⟨s, hs₀_U s⟩)
    let δ : ℝ := if hne : t_fin.Nonempty then t_fin.inf' hne δ₀ else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun s _ => hδ₀_pos s
      · exact zero_lt_one
    refine ⟨δ, hδ_pos, fun s h hh => ?_⟩
    have hs_mem := ht_cov (mem_univ s)
    simp only [mem_iUnion, exists_prop] at hs_mem
    obtain ⟨s₀, hs₀_fin, hs_U⟩ := hs_mem
    have hne : t_fin.Nonempty := ⟨s₀, hs₀_fin⟩
    have hδ_le : δ ≤ δ₀ s₀ := by
      simp only [δ, hne, ↓reduceDIte]; exact Finset.inf'_le δ₀ hs₀_fin
    have h1 : (∫ w, |G s w - G s₀ w|) < ε / 3 := hU_bd s₀ s hs_U
    have h2 : (∫ w, |G s₀ (w + h) - G s₀ w|) < ε / 3 := htr_bd s₀ h (hh.trans_le hδ_le)
    have h3 : (∫ w, |G s (w + h) - G s₀ (w + h)|) = ∫ w, |G s w - G s₀ w| :=
      integral_add_right_eq_self (fun w => |G s w - G s₀ w|) h
    have hi1 : Integrable (fun w => |G s (w + h) - G s w|) volume :=
      (((hG_int s).comp_add_right h).sub (hG_int s)).abs
    have hi_a : Integrable (fun w => |G s (w + h) - G s₀ (w + h)|) volume :=
      (((hG_int s).comp_add_right h).sub ((hG_int s₀).comp_add_right h)).abs
    have hi_b : Integrable (fun w => |G s₀ (w + h) - G s₀ w|) volume :=
      (((hG_int s₀).comp_add_right h).sub (hG_int s₀)).abs
    have hi_c : Integrable (fun w => |G s₀ w - G s w|) volume :=
      ((hG_int s₀).sub (hG_int s)).abs
    have hi_ab : Integrable (fun w => |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w|) volume :=
      hi_a.add hi_b
    have hi2 : Integrable (fun w => |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w| + |G s₀ w - G s w|) volume :=
      hi_ab.add hi_c
    have htri : (∫ w, |G s (w + h) - G s w|) ≤
        (∫ w, |G s (w + h) - G s₀ (w + h)|) + (∫ w, |G s₀ (w + h) - G s₀ w|) + (∫ w, |G s₀ w - G s w|) := by
      have hsum_int : (∫ w, |G s (w + h) - G s₀ (w + h)| + |G s₀ (w + h) - G s₀ w| + |G s₀ w - G s w|) =
          (∫ w, |G s (w + h) - G s₀ (w + h)|) + (∫ w, |G s₀ (w + h) - G s₀ w|) + (∫ w, |G s₀ w - G s w|) := by
        rw [integral_add hi_ab hi_c, integral_add hi_a hi_b]
      rw [← hsum_int]
      refine integral_mono hi1 hi2 fun w => ?_
      have hstep1 := abs_sub_le (G s (w + h)) (G s₀ (w + h)) (G s w)
      have hstep2 := abs_sub_le (G s₀ (w + h)) (G s₀ w) (G s w)
      linarith
    have hsym : (∫ w, |G s₀ w - G s w|) = ∫ w, |G s w - G s₀ w| :=
      integral_congr_ae (ae_of_all _ fun w => abs_sub_comm _ _)
    linarith

  have hJ₂ : ∃ J₂ : ℝ, ∀ s : Segment, Integrable (fun w => w ^ 2 * G s w) volume ∧ (∫ w, w ^ 2 * G s w) ≤ J₂ := by
    let c_min : ℝ := min (A_min / 2) (B_min / 2)
    have hc_pos : 0 < c_min := lt_min (half_pos hAmin_pos) (half_pos hBmin_pos)
    let G_half : ℝ → ℝ := MovingPlanes.sphericalLag l (A_min / 2) (B_min / 2) e₀
    have hGhalf_int : Integrable G_half volume :=
      TailsAndChart.spherical_subcritical he hl hln (half_pos hAmin_pos) (half_pos hBmin_pos)
    let C_w : ℝ := 2 / c_min ^ 2
    have hCw_pos : 0 < C_w := by positivity
    have hw_bound : ∀ (s : Segment) (w : ℝ), w ^ 2 * G s w ≤ C_w * G_half w := fun s w => by
      have h1 : w ^ 2 * G s w ≤ w ^ 2 * G_dom w :=
        mul_le_mul_of_nonneg_left (hG_le_dom s w) (sq_nonneg w)
      have h2 : w ^ 2 ≤ C_w * Real.exp (c_min * |w|) := by
        have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc_pos.le (abs_nonneg w))
        have hsq : (c_min * |w|) ^ 2 / 2 ≤ Real.exp (c_min * |w|) := by
          linarith [mul_nonneg hc_pos.le (abs_nonneg w)]
        rw [mul_pow, sq_abs] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq hCw_pos.le
        have hsimp : C_w * (c_min ^ 2 * w ^ 2 / 2) = w ^ 2 := by
          dsimp only [C_w]; field_simp [hc_pos.ne']
        linarith
      have h3 : Real.exp (c_min * |w|) * G_dom w ≤ G_half w := by
        have htil := sphericalLag_tilted l A_min B_min (1 / 2) e₀ w
        have hhalf_eq : MovingPlanes.sphericalLag l ((1 - 1 / 2) * A_min) ((1 - 1 / 2) * B_min) e₀ w = G_half w := by
          dsimp only [G_half]; congr 1 <;> ring
        rw [hhalf_eq] at htil
        rw [← htil, mul_comm (G_dom w)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
        have hcm1 : c_min ≤ B_min / 2 := min_le_right _ _
        have hcm2 : c_min ≤ A_min / 2 := min_le_left _ _
        have habs_eq : |w| = max w 0 + max (-w) 0 := by
          rcases le_total 0 w with hw | hw
          · rw [abs_of_nonneg hw, max_eq_left hw, max_eq_right (neg_nonpos.mpr hw), add_zero]
          · rw [abs_of_nonpos hw, max_eq_right hw, max_eq_left (neg_nonneg.mpr hw), zero_add]
        rw [habs_eq, mul_add]
        linarith [mul_le_mul_of_nonneg_right hcm1 (le_max_right w 0),
          mul_le_mul_of_nonneg_right hcm2 (le_max_right (-w) 0)]
      calc w ^ 2 * G s w ≤ w ^ 2 * G_dom w := h1
        _ ≤ (C_w * Real.exp (c_min * |w|)) * G_dom w :=
            mul_le_mul_of_nonneg_right h2 (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
        _ = C_w * (Real.exp (c_min * |w|) * G_dom w) := by ring
        _ ≤ C_w * G_half w := mul_le_mul_of_nonneg_left h3 hCw_pos.le
    refine ⟨C_w * ∫ w, G_half w, fun s => ?_⟩
    have hint_s : Integrable (fun w => w ^ 2 * G s w) volume := by
      refine (hGhalf_int.const_mul C_w).mono'
        (((measurable_id.pow_const 2).mul (measurable_sphericalLag _ _ _ _)).aestronglyMeasurable)
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg w) (hG_nn s w))]
      exact hw_bound s w
    refine ⟨hint_s, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono hint_s (hGhalf_int.const_mul C_w) (hw_bound s)

  have hIG : ∃ IG_max : ℝ, 0 < IG_max ∧ ∀ s : Segment, (∫ w, G s w) ≤ IG_max := by
    refine ⟨max (∫ w, G_dom w) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => ?_⟩
    exact (integral_mono (hG_int s) hGdom_int (hG_le_dom s)).trans (le_max_left _ _)
  exact ⟨hpos, hcont, hmod, hJ₂, hIG⟩

lemma fiber_comparison_bounds {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    let l := (n : ℝ) - E.α
    let ω := (volume : Measure (Space n)).toSphere.real univ
    let c₁ := ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.Q + 1) * (E.b - E.γ))
    let c₂ := ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.P + 1) * (E.a - E.β))
    let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
    0 < c₁ ∧ 0 < c₂ ∧ 1 ≤ C₂ ∧
    (∀ t, c₁ * x.2 t ^ E.Q ≤ x.1 t) ∧
    (∀ t, c₂ * x.1 t ^ E.P ≤ x.2 t) ∧
    (∀ t s, x.1 t / x.1 s ≤ C₂ * Real.exp ((E.a - E.β) * max (t - s) 0 + (E.b - E.γ) * max (s - t) 0)) ∧
    (∀ t s, x.2 t / x.2 s ≤ C₂ * Real.exp ((E.b - E.γ) * max (t - s) 0 + (E.a - E.β) * max (s - t) 0)) := by
  intro l ω c₁ c₂ C₂
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP : 0 < E.P := hid.P_pos
  have hQ : 0 < E.Q := hid.Q_pos
  have hA : 0 < E.a - E.β := hid.A_pos
  have hB : 0 < E.b - E.γ := hid.B_pos
  have hAB : E.a - E.β + (E.b - E.γ) = l := hid.sumAB
  have hl : 0 < l := sub_pos.mpr E.admissible.subdim
  have hln : l < n := sub_lt_self _ E.admissible.order
  have hω_pos : 0 < ω := surface_real_univ_pos hn
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hC₂_ge : 1 ≤ C₂ := by
    have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ l := Real.one_le_rpow one_le_two hl.le
    have h3l : (1 : ℝ) ≤ (3 : ℝ) ^ l := Real.one_le_rpow (by norm_num) hl.le
    have hfrac : 0 < (n : ℝ) / ((n : ℝ) - l) := div_pos (LiebExistence.dim_pos E) (sub_pos.mpr hln)
    have hsum : 1 ≤ (2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l := by
      linarith [mul_pos (zero_lt_one.trans_le h2l) hfrac]
    dsimp only [C₂]
    nlinarith
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos

  have hG_int : Integrable (cylOfExponents E).G volume :=
    TailsAndChart.spherical_subcritical he hl hln hA hB
  have hanti_u : Antitone (fun s => Real.exp (-(E.a - E.β) * s) * x.1 s) := by
    intro s₁ s₂ h12
    have h1 : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp s₁) = Real.exp (-(E.a - E.β) * s₁) * x.1 s₁ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    have h2 : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp s₂) = Real.exp (-(E.a - E.β) * s₂) * x.1 s₂ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    dsimp only
    rw [← h1, ← h2]
    exact hdec.1.antitoneOn (Real.exp_pos s₁) (Real.exp_pos s₂) (Real.exp_le_exp.mpr h12)
  have hanti_v : Antitone (fun s => Real.exp (-(E.b - E.γ) * s) * x.2 s) := by
    intro s₁ s₂ h12
    have h1 : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp s₁) = Real.exp (-(E.b - E.γ) * s₁) * x.2 s₁ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    have h2 : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp s₂) = Real.exp (-(E.b - E.γ) * s₂) * x.2 s₂ := by
      unfold SecantSpectrum.unroll; rw [Real.log_exp]; ring_nf
    dsimp only
    rw [← h1, ← h2]
    exact hdec.2.antitoneOn (Real.exp_pos s₁) (Real.exp_pos s₂) (Real.exp_le_exp.mpr h12)
  have heq1 : ∀ t, Integrable (fun s => (cylOfExponents E).G (t - s) * x.2 s ^ E.Q) volume ∧
      x.1 t = ∫ s, (cylOfExponents E).G (t - s) * x.2 s ^ E.Q := fun t => by
    have h := congrFun (congrArg Prod.fst hx.1.1) t
    simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
      TailsAndChart.fields] at h
    change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
    have heqt : x.1 t = ∫ s, (cylOfExponents E).G (t - s) * x.2 s ^ E.Q := by
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx1_pos t).ne'), heqt⟩
  have heq2 : ∀ t, Integrable (fun s => TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P) volume ∧
      x.2 t = ∫ s, TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P := fun t => by
    have h := congrFun (congrArg Prod.snd hx.1.1) t
    simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
    change x.2 t = ∫ z, (cylOfExponents E).G z * x.1 (t + z) ^ E.P at h
    have heqt : x.2 t = ∫ s, TailsAndChart.rev (cylOfExponents E).G (t - s) * x.1 s ^ E.P := by
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (t + z) ^ E.P) t]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [TailsAndChart.rev]
      rw [add_sub_cancel, neg_sub]
    exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx2_pos t).ne'), heqt⟩
  have hloc1 : IntegrableOn (fun w => (cylOfExponents E).G w * Real.exp (-E.Q * (E.b - E.γ) * w)) (Icc 0 1) volume := by
    refine hG_int.integrableOn.mono'
      (((measurable_sphericalLag _ _ _ _).mul (by fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun w hw => ?_)
    have hnn : 0 ≤ (cylOfExponents E).G w := MovingPlanes.sphericalLag_nonneg _ _ _ _ w
    have hQB : 0 < E.Q * (E.b - E.γ) := mul_pos hQ hB
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnn
      (Real.exp_le_one_iff.mpr (by nlinarith [hw.1, hQB]))
  have hloc2 : IntegrableOn (fun w => TailsAndChart.rev (cylOfExponents E).G w * Real.exp (-E.P * (E.a - E.β) * w)) (Icc 0 1) volume := by
    have hrev_int : Integrable (TailsAndChart.rev (cylOfExponents E).G) volume := hG_int.comp_neg
    refine hrev_int.integrableOn.mono'
      ((((measurable_sphericalLag _ _ _ _).comp measurable_neg).mul (by fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun w hw => ?_)
    have hnn : 0 ≤ TailsAndChart.rev (cylOfExponents E).G w := MovingPlanes.sphericalLag_nonneg _ _ _ _ (-w)
    have hPA : 0 < E.P * (E.a - E.β) := mul_pos hP hA
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnn
      (Real.exp_le_one_iff.mpr (by nlinarith [hw.1, hPA]))
  have hc1_le : c₁ ≤ ∫ w in Icc (0 : ℝ) 1, (cylOfExponents E).G w * Real.exp (-E.Q * (E.b - E.γ) * w) := by
    have hconst : c₁ = ∫ _w in Icc (0 : ℝ) 1, c₁ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne)) hloc1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with w hw hw0
    have hr1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw0))
    have hang := (angularMass_bounds he hl (Real.exp_pos _).le hr1).1
    dsimp only [c₁, cylOfExponents, MovingPlanes.sphericalLag]
    rw [max_eq_left hw.1, max_eq_right (neg_nonpos.mpr hw.1), mul_zero, sub_zero]
    have hexp_le : Real.exp (-(E.Q + 1) * (E.b - E.γ)) ≤ Real.exp (-(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w) := by
      apply Real.exp_le_exp.mpr
      have : -(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w = -(E.Q + 1) * (E.b - E.γ) * w := by ring
      rw [this]
      have hQB1 : 0 < (E.Q + 1) * (E.b - E.γ) := mul_pos (by linarith) hB
      nlinarith [hw.2, hQB1]
    calc ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.Q + 1) * (E.b - E.γ))
        ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.Q + 1) * (E.b - E.γ)) :=
          mul_le_mul_of_nonneg_right hang (Real.exp_pos _).le
      _ ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.b - E.γ) * w + -E.Q * (E.b - E.γ) * w) :=
          mul_le_mul_of_nonneg_left hexp_le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ = Real.exp (-(E.b - E.γ) * w) *
          MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-E.Q * (E.b - E.γ) * w) := by rw [Real.exp_add]; ring
  have hc2_le : c₂ ≤ ∫ w in Icc (0 : ℝ) 1, TailsAndChart.rev (cylOfExponents E).G w * Real.exp (-E.P * (E.a - E.β) * w) := by
    have hconst : c₂ = ∫ _w in Icc (0 : ℝ) 1, c₂ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [hconst]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Icc_lt_top.ne)) hloc2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with w hw hw0
    have hr1 : Real.exp (-|w|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hw0))
    have hang := (angularMass_bounds he hl (Real.exp_pos _).le hr1).1
    change c₂ ≤ TailsAndChart.rev (MovingPlanes.sphericalLag l (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n)) w *
      Real.exp (-E.P * (E.a - E.β) * w)
    rw [sphericalLag_rev]
    dsimp only [c₂, MovingPlanes.sphericalLag]
    rw [max_eq_left hw.1, max_eq_right (neg_nonpos.mpr hw.1), mul_zero, sub_zero]
    have hexp_le : Real.exp (-(E.P + 1) * (E.a - E.β)) ≤ Real.exp (-(E.a - E.β) * w + -E.P * (E.a - E.β) * w) := by
      apply Real.exp_le_exp.mpr
      have : -(E.a - E.β) * w + -E.P * (E.a - E.β) * w = -(E.P + 1) * (E.a - E.β) * w := by ring
      rw [this]
      have hPA1 : 0 < (E.P + 1) * (E.a - E.β) := mul_pos (by linarith) hA
      nlinarith [hw.2, hPA1]
    calc ω * (2 : ℝ) ^ (-l) * Real.exp (-(E.P + 1) * (E.a - E.β))
        ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.P + 1) * (E.a - E.β)) :=
          mul_le_mul_of_nonneg_right hang (Real.exp_pos _).le
      _ ≤ MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-(E.a - E.β) * w + -E.P * (E.a - E.β) * w) :=
          mul_le_mul_of_nonneg_left hexp_le (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ = Real.exp (-(E.a - E.β) * w) *
          MovingPlanes.angularMass l (SecantSpectrum.standardPole n) (Real.exp (-|w|)) *
          Real.exp (-E.P * (E.a - E.β) * w) := by rw [Real.exp_add]; ring
  have hcross1 : ∀ t, c₁ * x.2 t ^ E.Q ≤ x.1 t := fun t =>
    (mul_le_mul_of_nonneg_right hc1_le (Real.rpow_pos_of_pos (hx2_pos t) _).le).trans
      (MorseCompactness.cylindrical_cross_lower hQ (MovingPlanes.sphericalLag_nonneg _ _ _ _) hx2_pos
        hanti_v hloc1 heq1 t)
  have hcross2 : ∀ t, c₂ * x.1 t ^ E.P ≤ x.2 t := fun t =>
    (mul_le_mul_of_nonneg_right hc2_le (Real.rpow_pos_of_pos (hx1_pos t) _).le).trans
      (MorseCompactness.cylindrical_cross_lower hP (fun w => MovingPlanes.sphericalLag_nonneg _ _ _ _ (-w)) hx1_pos
        hanti_u hloc2 heq2 t)

  obtain ⟨_, hReg1, hReg2, hrow1, hrow2⟩ := solves_of_fiber E hx
  let z := physicalPairOfFields E x
  let e₀ := SecantSpectrum.standardPole n
  have hne_exp : ∀ t : ℝ, Real.exp t • e₀ ≠ 0 := fun t h0 => by
    have := congrArg norm h0
    rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one, norm_zero] at this
    exact (Real.exp_pos t).ne' this
  have hnm_exp : ∀ t : ℝ, ‖Real.exp t • e₀‖ = Real.exp t := fun t => by
    rw [norm_smul, he, Real.norm_of_nonneg (Real.exp_pos t).le, mul_one]

  have hratio1 : ∀ t s, x.1 t / x.1 s ≤ C₂ * Real.exp ((E.a - E.β) * max (t - s) 0 + (E.b - E.γ) * max (s - t) 0) := by
    let F₂ : ℝ → ℝ := fun r => r ^ (-E.γ) * (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ E.Q
    have hF₂_nn : ∀ r, 0 < r → 0 ≤ F₂ r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_pos (Real.exp_pos _) (hx2_pos _)).le) _)
    have hF₂_anti : AntitoneOn F₂ (Ioi 0) := by
      intro r₁ hr₁ r₂ hr₂ h12
      have hpos1 : 0 < Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₁ :=
        mul_pos (Real.rpow_pos_of_pos hr₁ _) (mul_pos (Real.exp_pos _) (hx2_pos _))
      have hpos2 : 0 < Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₂ :=
        mul_pos (Real.rpow_pos_of_pos hr₂ _) (mul_pos (Real.exp_pos _) (hx2_pos _))
      have hphys_le : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₂ ≤
          Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r₁ :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.right))
          (hdec.2.antitoneOn hr₁ hr₂ h12) (mul_pos (Real.exp_pos _) (hx2_pos _)).le (Real.rpow_pos_of_pos hr₁ _).le
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.right))
        (Real.rpow_le_rpow hpos2.le hphys_le hQ.le) (Real.rpow_pos_of_pos hpos2 _).le (Real.rpow_pos_of_pos hr₁ _).le
    have hF₂_meas : Measurable F₂ := by
      unfold F₂ Secant.physical Secant.factor
      exact (measurable_id.pow_const (-E.γ)).mul (((measurable_id.pow_const (-E.γ)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.Q)
    have hF₂_eq_X : ∀ t : ℝ, MovingPlanes.X l E.γ E.Q z.2 (Real.exp t • e₀) =
        ∫ y, riesz l (Real.exp t • e₀) y * F₂ ‖y‖ := fun t => rfl
    have hF₂_int : ∀ t : ℝ, Integrable (fun y => riesz l (Real.exp t • e₀) y * F₂ ‖y‖) := fun t => by
      apply Integrable.of_integral_ne_zero
      rw [← hF₂_eq_X t]
      have hpos := hReg1.pos (Real.exp t • e₀) (hne_exp t)
      rw [hrow1 _ (hne_exp t)] at hpos
      exact (pos_of_mul_pos_right hpos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne_exp t)) _).le).ne'
    have hx1_B : ∀ t : ℝ, x.1 t = Real.exp (-(E.b - E.γ) * t) * MovingPlanes.B l F₂ e₀ t := fun t => by
      have hr := hrow1 (Real.exp t • e₀) (hne_exp t)
      simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm_exp t] at hr
      have hX_val : SecantSpectrum.unroll (E.a - E.β) x.1 (Real.exp t) =
          MovingPlanes.X l E.γ E.Q z.2 (Real.exp t • e₀) :=
        mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos t) (-E.β)).ne' hr
      unfold MovingPlanes.B
      rw [← hF₂_eq_X t, ← hX_val]
      unfold SecantSpectrum.unroll
      rw [Real.log_exp, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : -(E.b - E.γ) * t + l * t + -((E.a - E.β) * t) = 0 := by linear_combination t * hAB.symm
      rw [h0, Real.exp_zero, one_mul]
    intro t s
    have hcc := (MovingPlanes.cylinder_comparison hl hln hF₂_nn hF₂_anti hF₂_meas he hF₂_int (fun t => x.1 t) hx1_B t s).2
    rw [show l - (E.b - E.γ) = E.a - E.β by linarith] at hcc
    exact (div_le_iff₀ (hx1_pos s)).mpr hcc

  have hratio2 : ∀ t s, x.2 t / x.2 s ≤ C₂ * Real.exp ((E.b - E.γ) * max (t - s) 0 + (E.a - E.β) * max (s - t) 0) := by
    let F₁ : ℝ → ℝ := fun r => r ^ (-E.β) * (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ E.P
    have hF₁_nn : ∀ r, 0 < r → 0 ≤ F₁ r := fun r hr =>
      mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _) (mul_pos (Real.exp_pos _) (hx1_pos _)).le) _)
    have hF₁_anti : AntitoneOn F₁ (Ioi 0) := by
      intro r₁ hr₁ r₂ hr₂ h12
      have hpos1 : 0 < Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₁ :=
        mul_pos (Real.rpow_pos_of_pos hr₁ _) (mul_pos (Real.exp_pos _) (hx1_pos _))
      have hpos2 : 0 < Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₂ :=
        mul_pos (Real.rpow_pos_of_pos hr₂ _) (mul_pos (Real.exp_pos _) (hx1_pos _))
      have hphys_le : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₂ ≤
          Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r₁ :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.left))
          (hdec.1.antitoneOn hr₁ hr₂ h12) (mul_pos (Real.exp_pos _) (hx1_pos _)).le (Real.rpow_pos_of_pos hr₁ _).le
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₁ h12 (neg_nonpos.mpr E.admissible.left))
        (Real.rpow_le_rpow hpos2.le hphys_le hP.le) (Real.rpow_pos_of_pos hpos2 _).le (Real.rpow_pos_of_pos hr₁ _).le
    have hF₁_meas : Measurable F₁ := by
      unfold F₁ Secant.physical Secant.factor
      exact (measurable_id.pow_const (-E.β)).mul (((measurable_id.pow_const (-E.β)).mul (SecantSpectrum.unroll_measurable _ _)).pow_const E.P)
    have hF₁_eq_X : ∀ t : ℝ, MovingPlanes.X l E.β E.P z.1 (Real.exp t • e₀) =
        ∫ y, riesz l (Real.exp t • e₀) y * F₁ ‖y‖ := fun t => rfl
    have hF₁_int : ∀ t : ℝ, Integrable (fun y => riesz l (Real.exp t • e₀) y * F₁ ‖y‖) := fun t => by
      apply Integrable.of_integral_ne_zero
      rw [← hF₁_eq_X t]
      have hpos := hReg2.pos (Real.exp t • e₀) (hne_exp t)
      rw [hrow2 _ (hne_exp t)] at hpos
      exact (pos_of_mul_pos_right hpos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne_exp t)) _).le).ne'
    have hx2_B : ∀ t : ℝ, x.2 t = Real.exp (-(E.a - E.β) * t) * MovingPlanes.B l F₁ e₀ t := fun t => by
      have hr := hrow2 (Real.exp t • e₀) (hne_exp t)
      simp only [physicalPairOfFields, Secant.physical, Secant.factor, hnm_exp t] at hr
      have hX_val : SecantSpectrum.unroll (E.b - E.γ) x.2 (Real.exp t) =
          MovingPlanes.X l E.β E.P z.1 (Real.exp t • e₀) :=
        mul_left_cancel₀ (Real.rpow_pos_of_pos (Real.exp_pos t) (-E.γ)).ne' hr
      unfold MovingPlanes.B
      rw [← hF₁_eq_X t, ← hX_val]
      unfold SecantSpectrum.unroll
      rw [Real.log_exp, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : -(E.a - E.β) * t + l * t + -((E.b - E.γ) * t) = 0 := by linear_combination t * hAB.symm
      rw [h0, Real.exp_zero, one_mul]
    intro t s
    have hcc := (MovingPlanes.cylinder_comparison hl hln hF₁_nn hF₁_anti hF₁_meas he hF₁_int (fun t => x.2 t) hx2_B t s).2
    rw [show l - (E.a - E.β) = E.b - E.γ by linarith] at hcc
    exact (div_le_iff₀ (hx2_pos s)).mpr hcc
  exact ⟨hc₁_pos, hc₂_pos, hC₂_ge, hcross1, hcross2, hratio1, hratio2⟩

lemma path_uniform_sup_and_energy {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s)) :
    (∃ M_sup : ℝ, 1 ≤ M_sup ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup) ∧
    (∃ c_low : ℝ, 0 < c_low ∧ c_low ≤ 1 ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t) ∧
    (∃ c_en : ℝ, 0 < c_en ∧ ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        c_en ≤ ∫ t, x.1 t ^ ((pathExponents e s).P + 1)) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  let l := (n : ℝ) - e.α
  let ω := (volume : Measure (Space n)).toSphere.real univ
  have hω_pos : 0 < ω := surface_real_univ_pos hn
  have : CompactSpace Segment := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (univ : Set Segment).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) := by
    have := (pathCylinder_continuous_params e).2.2.1
    exact this.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) := by
    have := (pathCylinder_continuous_params e).2.2.2
    exact this.congr fun s => (pathExponents_Q e s).symm
  obtain ⟨sPmax, _, hPmax⟩ := isCompact_univ.exists_isMaxOn hne hP_cont.continuousOn
  obtain ⟨sQmax, _, hQmax⟩ := isCompact_univ.exists_isMaxOn hne hQ_cont.continuousOn
  obtain ⟨sPQmin, _, hPQmin⟩ := isCompact_univ.exists_isMinOn hne (hP_cont.mul hQ_cont).continuousOn
  let P_max := (pathExponents e sPmax).P
  let Q_max := (pathExponents e sQmax).Q
  let PQ_min := (pathExponents e sPQmin).P * (pathExponents e sPQmin).Q
  have hPmax_pos : 0 < P_max := (Riesz.steinWeiss (pathExponents e sPmax).admissible).P_pos
  have hQmax_pos : 0 < Q_max := (Riesz.steinWeiss (pathExponents e sQmax).admissible).Q_pos
  have hPQmin_gt : 1 < PQ_min := (pathExponents e sPQmin).product
  let R_max := max P_max Q_max
  have hRmax_pos : 0 < R_max := lt_max_of_lt_left hPmax_pos

  let c_low : ℝ := min 1 (ω * (2 : ℝ) ^ (-l) * Real.exp (-(R_max + 1) * l))
  have hc_low_pos : 0 < c_low := lt_min zero_lt_one (by positivity)
  have hc_low_le1 : c_low ≤ 1 := min_le_left _ _
  have hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t := fun s x hx t => by
    have hx' : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    have hcb := fiber_comparison_bounds (pathExponents e s) hx' (hdec_all s x hx')
    have hA_le : (pathExponents e s).a - (pathExponents e s).β ≤ l := by
      have hs : (pathExponents e s).a - (pathExponents e s).β + ((pathExponents e s).b - (pathExponents e s).γ) = l :=
        (Riesz.steinWeiss (pathExponents e s).admissible).sumAB
      have hB : 0 < (pathExponents e s).b - (pathExponents e s).γ :=
        (Riesz.steinWeiss (pathExponents e s).admissible).B_pos
      linarith
    have hB_le : (pathExponents e s).b - (pathExponents e s).γ ≤ l := by
      have hs : (pathExponents e s).a - (pathExponents e s).β + ((pathExponents e s).b - (pathExponents e s).γ) = l :=
        (Riesz.steinWeiss (pathExponents e s).admissible).sumAB
      have hA : 0 < (pathExponents e s).a - (pathExponents e s).β :=
        (Riesz.steinWeiss (pathExponents e s).admissible).A_pos
      linarith
    have hPs_le : (pathExponents e s).P ≤ R_max := (hPmax (mem_univ s)).trans (le_max_left _ _)
    have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
    have hc1 : c_low ≤ ω * (2 : ℝ) ^ (-l) * Real.exp (-((pathExponents e s).Q + 1) * ((pathExponents e s).b - (pathExponents e s).γ)) := by
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
      have hB0 : 0 < (pathExponents e s).b - (pathExponents e s).γ := (Riesz.steinWeiss (pathExponents e s).admissible).B_pos
      nlinarith
    have hc2 : c_low ≤ ω * (2 : ℝ) ^ (-l) * Real.exp (-((pathExponents e s).P + 1) * ((pathExponents e s).a - (pathExponents e s).β)) := by
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
      have hA0 : 0 < (pathExponents e s).a - (pathExponents e s).β := (Riesz.steinWeiss (pathExponents e s).admissible).A_pos
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right hc1 (Real.rpow_pos_of_pos (hx.2.2.1.pos t) _).le).trans (hcb.2.2.2.1 t),
      (mul_le_mul_of_nonneg_right hc2 (Real.rpow_pos_of_pos (hx.2.1.pos t) _).le).trans (hcb.2.2.2.2.1 t)⟩

  let M_sup : ℝ := max 1 (c_low ^ (-(R_max + 1) / (PQ_min - 1)))
  have hM_sup_ge1 : 1 ≤ M_sup := le_max_left _ _
  have hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup := fun s x hx t => by
    have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
    have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
    have hPQ := (pathExponents e s).product
    have hcr := hcross_all s x hx t
    have hup := MorseCompactness.universal_sup_upper hP0 hQ0 hPQ hc_low_pos hc_low_pos
      (hx.2.1.pos t) (hx.2.2.1.pos t) hcr.1 hcr.2
    have hPQ_ge : PQ_min - 1 ≤ (pathExponents e s).P * (pathExponents e s).Q - 1 := by
      have hPQ_s : PQ_min ≤ (pathExponents e s).P * (pathExponents e s).Q := hPQmin (mem_univ s)
      linarith
    have hPQm_pos : 0 < PQ_min - 1 := sub_pos.mpr hPQmin_gt
    have hPs_le : (pathExponents e s).P ≤ R_max := (hPmax (mem_univ s)).trans (le_max_left _ _)
    have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
    have hbase : ∀ (r : ℝ), 0 < r → r ≤ R_max →
        (c_low * c_low ^ r) ^ (-(1 / ((pathExponents e s).P * (pathExponents e s).Q - 1))) ≤ M_sup := fun r hr0 hrR => by
      have hcomb : c_low * c_low ^ r = c_low ^ (1 + r) := by
        rw [Real.rpow_one_add' hc_low_pos.le (by linarith)]
      rw [hcomb, ← Real.rpow_mul hc_low_pos.le]
      have hexp : -(R_max + 1) / (PQ_min - 1) ≤ (1 + r) * -(1 / ((pathExponents e s).P * (pathExponents e s).Q - 1)) := by
        rw [neg_div, mul_neg, neg_le_neg_iff, mul_one_div]
        exact div_le_div₀ (by linarith) (by linarith) hPQm_pos hPQ_ge
      exact (Real.rpow_le_rpow_of_exponent_ge hc_low_pos hc_low_le1 hexp).trans (le_max_right _ _)
    exact ⟨hup.1.trans (hbase _ hQ0 hQs_le), hup.2.trans (hbase _ hP0 hPs_le)⟩

  obtain ⟨_, _, hG_mod, _, ⟨IG_max, hIG_pos, hIG_le⟩⟩ := path_kernel_props e
  let IG₁ : ℝ := max IG_max 1
  have hIG₁_ge1 : 1 ≤ IG₁ := le_max_right _ _
  have hIG₁_pos : 0 < IG₁ := lt_of_lt_of_le zero_lt_one hIG₁_ge1
  let c₀ : ℝ := IG₁ ^ (-(1 + R_max) / (PQ_min - 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hIG₁_pos _
  let M_src : ℝ := M_sup ^ R_max
  have hMsrc_pos : 0 < M_src := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM_sup_ge1) _
  obtain ⟨δ, hδ_pos, hδ_mod⟩ := hG_mod (c₀ / (2 * M_src)) (by positivity)
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  let c_en : ℝ := 2 * δ' * (min 1 (c₀ / 2)) ^ (P_max + 1)
  have hc_en_pos : 0 < c_en := by
    have : 0 < min 1 (c₀ / 2) := lt_min zero_lt_one (half_pos hc₀_pos)
    dsimp only [c_en]; positivity
  have hen_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        c_en ≤ ∫ t, x.1 t ^ ((pathExponents e s).P + 1) := fun s x hx => by
    have hP0 : 0 < (pathExponents e s).P := (Riesz.steinWeiss (pathExponents e s).admissible).P_pos
    have hQ0 : 0 < (pathExponents e s).Q := (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos
    have hPQ := (pathExponents e s).product
    have hx' : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    have hint1 : Integrable (fun t => x.1 t ^ ((pathExponents e s).P + 1)) volume :=
      (fiber_regular_and_energy (pathExponents e s) hx').2.2.2.2.1

    have hex_max : ∀ f : C₀(ℝ, ℝ), (∀ t, 0 < f t) → ∃ t₀ : ℝ, ∀ t, f t ≤ f t₀ := fun f hf_pos => by
      have h0 : Tendsto f (cocompact ℝ) (𝓝 0) := f.zero_at_infty'
      have hev := h0.eventually (gt_mem_nhds (hf_pos 0))
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hev
      obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp hev.1
      obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp hev.2
      let R : ℝ := max (max (-R₁) R₂) 1
      have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
      obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
        ⟨0, by linarith, hR0⟩ f.continuous.continuousOn
      refine ⟨t₀, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-R) R
      · exact ht₀_max ht
      · have h0_le : f 0 ≤ f t₀ := ht₀_max ⟨by linarith, hR0⟩
        have hlt : f t < f 0 := by
          rcases lt_or_ge t (-R) with hlt' | hge'
          · exact hR₁ t (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
          · have hgt' : R < t := by
              by_contra hle; push Not at hle; exact ht ⟨hge', hle⟩
            exact hR₂ t (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
        exact hlt.le.trans h0_le
    obtain ⟨t₀, ht₀⟩ := hex_max x.1 hx.2.1.pos
    obtain ⟨s₀, hs₀⟩ := hex_max x.2 hx.2.2.1.pos
    have hG_int_s : Integrable (pathCylinder e s.1).G volume :=
      TailsAndChart.spherical_subcritical (SecantSpectrum.standardPole_unit hn) hl
        (sub_lt_self _ e.admissible.order) (pathA_pos e s.2) (pathB_pos e s.2)
    have heq1_s : ∀ t, x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1 at h
      rw [← pathExponents_Q e s] at h
      rw [h, ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
      simp_rw [sub_sub_cancel]
    have heq2_s : ∀ y, x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1 at h
      rw [← pathExponents_P e s] at h
      rw [h, ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
      simp_rw [add_sub_cancel]
    have hMu_le : x.1 t₀ ≤ IG₁ * x.2 s₀ ^ (pathExponents e s).Q := by
      rw [heq1_s t₀]
      have hdom : Integrable (fun y => (pathCylinder e s.1).G (t₀ - y) * x.2 s₀ ^ (pathExponents e s).Q) volume :=
        (hG_int_s.comp_sub_left t₀).mul_const _
      have hint_row : Integrable (fun y => (pathCylinder e s.1).G (t₀ - y) * x.2 y ^ (pathExponents e s).Q) volume :=
        Integrable.of_integral_ne_zero ((heq1_s t₀).symm.trans_ne (hx.2.1.pos t₀).ne')
      have hle : (∫ y, (pathCylinder e s.1).G (t₀ - y) * x.2 y ^ (pathExponents e s).Q) ≤
          ∫ y, (pathCylinder e s.1).G (t₀ - y) * x.2 s₀ ^ (pathExponents e s).Q :=
        integral_mono hint_row hdom fun y =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.2.2.1.pos y).le (hs₀ y) hQ0.le)
            (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
      rw [integral_mul_const, integral_sub_left_eq_self (pathCylinder e s.1).G volume t₀] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ((hIG_le s).trans (le_max_left _ _))
        (Real.rpow_pos_of_pos (hx.2.2.1.pos s₀) _).le)
    have hMv_le : x.2 s₀ ≤ IG₁ * x.1 t₀ ^ (pathExponents e s).P := by
      rw [heq2_s s₀]
      have hdom : Integrable (fun t => (pathCylinder e s.1).G (t - s₀) * x.1 t₀ ^ (pathExponents e s).P) volume :=
        (hG_int_s.comp_sub_right s₀).mul_const _
      have hint_col : Integrable (fun t => (pathCylinder e s.1).G (t - s₀) * x.1 t ^ (pathExponents e s).P) volume :=
        Integrable.of_integral_ne_zero ((heq2_s s₀).symm.trans_ne (hx.2.2.1.pos s₀).ne')
      have hle : (∫ t, (pathCylinder e s.1).G (t - s₀) * x.1 t ^ (pathExponents e s).P) ≤
          ∫ t, (pathCylinder e s.1).G (t - s₀) * x.1 t₀ ^ (pathExponents e s).P :=
        integral_mono hint_col hdom fun t =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.2.1.pos t).le (ht₀ t) hP0.le)
            (MovingPlanes.sphericalLag_nonneg _ _ _ _ _)
      rw [integral_mul_const, integral_sub_right_eq_self (pathCylinder e s.1).G s₀] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ((hIG_le s).trans (le_max_left _ _))
        (Real.rpow_pos_of_pos (hx.2.1.pos t₀) _).le)
    have hlow_t₀ : c₀ ≤ x.1 t₀ := by
      have hsb := (MorseCompactness.sup_lower_bound hP0 hQ0 hPQ hIG₁_pos (hx.2.1.pos t₀) (hx.2.2.1.pos s₀)
        hMu_le hMv_le).1
      refine le_trans ?_ hsb
      apply Real.rpow_le_rpow_of_exponent_le hIG₁_ge1
      have hPQ_ge : PQ_min - 1 ≤ (pathExponents e s).P * (pathExponents e s).Q - 1 := by
        have hPQ_s : PQ_min ≤ (pathExponents e s).P * (pathExponents e s).Q := hPQmin (mem_univ s)
        linarith
      have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hPQmin_gt) hPQ_ge
    have hmod_x1 : ∀ t, |t - t₀| ≤ δ' → |x.1 t - x.1 t₀| ≤ c₀ / 2 := fun t ht => by
      have hsrc_bd : ∀ y, |x.2 y ^ (pathExponents e s).Q| ≤ M_src := fun y => by
        have hy_pos : 0 < x.2 y := hx.2.2.1.pos y
        rw [abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
        have hyM : x.2 y ≤ M_sup := (hsup_all s x hx y).2
        have hQs_le : (pathExponents e s).Q ≤ R_max := (hQmax (mem_univ s)).trans (le_max_right _ _)
        exact (Real.rpow_le_rpow hy_pos.le hyM hQ0.le).trans
          (Real.rpow_le_rpow_of_exponent_le hM_sup_ge1 hQs_le)
      have hdiff := MorseCompactness.convolution_diff_le hMsrc_pos.le hG_int_s
        (x.2.continuous.measurable.pow_const _).aestronglyMeasurable hsrc_bd heq1_s t t₀
      have hlt : |t - t₀| < δ := ht.trans_lt (half_lt_self hδ_pos)
      have hG_small := hδ_mod s (t - t₀) hlt
      calc |x.1 t - x.1 t₀| ≤ M_src * ∫ w, |(pathCylinder e s.1).G (w + (t - t₀)) - (pathCylinder e s.1).G w| := hdiff
        _ ≤ M_src * (c₀ / (2 * M_src)) := mul_le_mul_of_nonneg_left hG_small.le hMsrc_pos.le
        _ = c₀ / 2 := by field_simp [hMsrc_pos.ne']
    have hel := MorseCompactness.energy_lower_of_modulus hP0 hc₀_pos hδ'_pos
      (fun t => (hx.2.1.pos t).le) hint1 hlow_t₀ hmod_x1
    refine le_trans ?_ hel
    dsimp only [c_en]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmin_pos : 0 < min 1 (c₀ / 2) := lt_min zero_lt_one (half_pos hc₀_pos)
    have hPs_mem : (pathExponents e s).P ≤ P_max := hPmax (mem_univ s)
    have hPs_le : (pathExponents e s).P + 1 ≤ P_max + 1 := by linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hmin_pos (min_le_left _ _) hPs_le).trans
      (Real.rpow_le_rpow hmin_pos.le (min_le_right _ _) (by linarith))
  exact ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, ⟨c_low, hc_low_pos, hc_low_le1, hcross_all⟩, ⟨c_en, hc_en_pos, hen_all⟩⟩

private lemma unif_majorant_pointwise {n : ℕ} {l A B P Q A_min B_min Q_max κ_min κ_max M_sup c_low C₂ : ℝ}
    {e₀ : Space n} {u v : ℝ → ℝ}
    (_hP1 : 1 < P) (hQ0 : 0 < Q) (_hPQ : 1 < P * Q) (hQmax : Q ≤ Q_max)
    (hM_sup : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1) (hC₂ : 1 ≤ C₂)
    (_hκ_min_pos : 0 < κ_min)
    (hκ_ge : κ_min ≤ (P - 1) / 2 - P * (max (1 - Q) 0 / 2))
    (hκ_le : (P - 1) / 2 - P * (max (1 - Q) 0 / 2) ≤ κ_max)
    (hA_min : A_min ≤ (1 - max (1 - Q) 0 / 2) * A)
    (hB_min : B_min ≤ (1 - max (1 - Q) 0 / 2) * B)
    (hu_pos : ∀ t, 0 < u t) (hv_pos : ∀ s, 0 < v s)
    (hu_le : ∀ t, u t ≤ M_sup) (hv_le : ∀ s, v s ≤ M_sup)
    (hvu : ∀ t, c_low * u t ^ P ≤ v t)
    (hv_ratio : ∀ t s, v t / v s ≤ C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0))
    (t s : ℝ) :
    |u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * v s ^ ((Q - 1) / 2)| ≤
      (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)) *
        u t ^ κ_min * MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
  let θ : ℝ := max (1 - Q) 0 / 2
  let κ : ℝ := (P - 1) / 2 - P * θ
  have hθ0 : 0 ≤ θ := div_nonneg (le_max_right _ _) zero_le_two
  have hθ_lt : θ < 1 / 2 := by
    have : max (1 - Q) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ]; linarith
  have hQθ_nn : 0 ≤ (Q - 1) / 2 + θ := by
    dsimp only [θ]
    rcases le_total 1 Q with h1Q | hQ1
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  have hQθ_le : (Q - 1) / 2 + θ ≤ (Q_max + 1) / 2 := by linarith
  have hG_nn : 0 ≤ MovingPlanes.sphericalLag l A B e₀ (t - s) := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hu_pos t) _).le hG_nn)
    (Real.rpow_pos_of_pos (hv_pos s) _).le)]

  have hvs_split : v s ^ ((Q - 1) / 2) = v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ) := by
    rw [← Real.rpow_add (hv_pos s)]; congr 1; ring
  have hvs_hi : v s ^ ((Q - 1) / 2 + θ) ≤ M_sup ^ ((Q_max + 1) / 2) :=
    (Real.rpow_le_rpow (hv_pos s).le (hv_le s) hQθ_nn).trans
      (Real.rpow_le_rpow_of_exponent_le hM_sup hQθ_le)
  have hvs_inv : (v s)⁻¹ ≤ C₂ * Real.exp (B * max (t - s) 0 + A * max (s - t) 0) * (v t)⁻¹ := by
    have h1 := hv_ratio t s
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (hv_pos t)).le
    have hL : v t / v s * (v t)⁻¹ = (v s)⁻¹ := by field_simp [(hv_pos t).ne', (hv_pos s).ne']
    rwa [hL] at h2
  have hvs_neg : v s ^ (-θ) ≤ C₂ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) * v t ^ (-θ) := by
    rw [Real.rpow_neg (hv_pos s).le, ← Real.inv_rpow (hv_pos s).le]
    have h1 := Real.rpow_le_rpow (inv_pos.mpr (hv_pos s)).le hvs_inv hθ0
    rw [Real.mul_rpow (mul_nonneg (by linarith) (Real.exp_pos _).le) (inv_pos.mpr (hv_pos t)).le,
      Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul,
      Real.inv_rpow (hv_pos t).le, ← Real.rpow_neg (hv_pos t).le, mul_comm _ θ] at h1
    have hCθ : C₂ ^ θ ≤ C₂ := by
      calc C₂ ^ θ ≤ C₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC₂ (by linarith)
        _ = C₂ := Real.rpow_one C₂
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCθ (Real.exp_pos _).le)
      (Real.rpow_pos_of_pos (hv_pos t) _).le)
  have hvt_neg : v t ^ (-θ) ≤ c_low⁻¹ * u t ^ (-(P * θ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos hc_low_pos (Real.rpow_pos_of_pos (hu_pos t) P))
      (hvu t) (neg_nonpos.mpr hθ0)
    rw [Real.mul_rpow hc_low_pos.le (Real.rpow_pos_of_pos (hu_pos t) P).le,
      ← Real.rpow_mul (hu_pos t).le, mul_neg] at h1
    have hcθ : c_low ^ (-θ) ≤ c_low⁻¹ := by
      rw [← Real.rpow_neg_one c_low]
      exact Real.rpow_le_rpow_of_exponent_ge hc_low_pos hc_low_le1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hcθ (Real.rpow_pos_of_pos (hu_pos t) _).le)
  have hu_comb : u t ^ ((P - 1) / 2) * u t ^ (-(P * θ)) ≤ M_sup ^ (κ_max - κ_min) * u t ^ κ_min := by
    rw [← Real.rpow_add (hu_pos t), show (P - 1) / 2 + -(P * θ) = κ from rfl]
    have hrat_le1 : u t / M_sup ≤ 1 := (div_le_one (zero_lt_one.trans_le hM_sup)).mpr (hu_le t)
    have hrat_pos : 0 < u t / M_sup := div_pos (hu_pos t) (zero_lt_one.trans_le hM_sup)
    have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup
    have h1 : (u t / M_sup) ^ κ ≤ (u t / M_sup) ^ κ_min :=
      Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 hκ_ge
    have h2 : u t ^ κ = M_sup ^ κ * (u t / M_sup) ^ κ := by
      rw [Real.div_rpow (hu_pos t).le hM0.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM0 _).ne']
    have h3 : M_sup ^ κ ≤ M_sup ^ κ_max := Real.rpow_le_rpow_of_exponent_le hM_sup hκ_le
    rw [h2]
    calc M_sup ^ κ * (u t / M_sup) ^ κ
        ≤ M_sup ^ κ_max * (u t / M_sup) ^ κ_min :=
          mul_le_mul h3 h1 (Real.rpow_pos_of_pos hrat_pos _).le (Real.rpow_pos_of_pos hM0 _).le
      _ = M_sup ^ (κ_max - κ_min) * u t ^ κ_min := by
          rw [Real.div_rpow (hu_pos t).le hM0.le, Real.rpow_sub hM0]
          ring
  have hG_dom : MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) ≤
      MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
    have hneg : -(t - s) = s - t := by ring
    rw [← hneg, sphericalLag_tilted]
    exact sphericalLag_mono_params hA_min hB_min (t - s)

  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂
  rw [hvs_split]
  have hstep1 : v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ) ≤
      M_sup ^ ((Q_max + 1) / 2) * (C₂ * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0)) * (c_low⁻¹ * u t ^ (-(P * θ)))) := by
    refine mul_le_mul hvs_hi ?_ (Real.rpow_pos_of_pos (hv_pos s) _).le (by positivity)
    exact hvs_neg.trans (mul_le_mul_of_nonneg_left hvt_neg (by positivity))
  have hstep2 : u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * (v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ)) ≤
      (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (u t ^ ((P - 1) / 2) * u t ^ (-(P * θ))) *
        (MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := by
    have := mul_le_mul_of_nonneg_left hstep1
      (mul_nonneg (Real.rpow_pos_of_pos (hu_pos t) ((P - 1) / 2)).le hG_nn)
    linarith
  calc u t ^ ((P - 1) / 2) * MovingPlanes.sphericalLag l A B e₀ (t - s) * (v s ^ ((Q - 1) / 2 + θ) * v s ^ (-θ))
      ≤ (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (u t ^ ((P - 1) / 2) * u t ^ (-(P * θ))) *
          (MovingPlanes.sphericalLag l A B e₀ (t - s) * Real.exp (θ * (B * max (t - s) 0 + A * max (s - t) 0))) := hstep2
    _ ≤ (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹) * (M_sup ^ (κ_max - κ_min) * u t ^ κ_min) *
          MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by
        have hu_pos_t : 0 < u t := hu_pos t
        refine mul_le_mul (mul_le_mul_of_nonneg_left hu_comb (by positivity)) hG_dom
          (mul_nonneg hG_nn (Real.exp_pos _).le) (by positivity)
    _ = (M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)) *
          u t ^ κ_min * MovingPlanes.sphericalLag l A_min B_min e₀ (t - s) := by ring

private lemma c0_abs_sub_le_dist (f g : C₀(ℝ, ℝ)) (t : ℝ) : |f t - g t| ≤ dist f g := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, ← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) t

private lemma c0_vanish_of_pow {α : Type*} [TopologicalSpace α] {S : Set α} {p₀ : α}
    (proj : α → C₀(ℝ, ℝ)) (hcont : Continuous proj)
    (hpos : ∀ p ∈ S, ∀ t, 0 < proj p t) (hp₀ : p₀ ∈ S)
    {C_unif κ_min δ : ℝ} (hC : 0 < C_unif) (hκ : 0 < κ_min) (hδ : 0 < δ) :
    ∃ M > 0,
      (∀ t, M < |t| → C_unif * (proj p₀ t) ^ κ_min ≤ δ) ∧
      (∀ᶠ p in 𝓝[S] p₀, ∀ t, M < |t| → C_unif * (proj p t) ^ κ_min ≤ δ) := by
  let η_u : ℝ := (δ / C_unif) ^ κ_min⁻¹
  have hηu_pos : 0 < η_u := Real.rpow_pos_of_pos (div_pos hδ hC) _
  have h0 := (proj p₀).zero_at_infty'.eventually (gt_mem_nhds (half_pos hηu_pos))
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at h0
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp h0.1
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp h0.2
  let M : ℝ := max (max (-R₁) R₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx0_small : ∀ t, M < |t| → proj p₀ t < η_u / 2 := fun t ht => by
    rcases lt_or_ge t 0 with htn | htp
    · rw [abs_of_neg htn] at ht
      exact hR₁ t (by linarith [le_max_left (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
    · rw [abs_of_nonneg htp] at ht
      exact hR₂ t (by linarith [le_max_right (-R₁) R₂, le_max_left (max (-R₁) R₂) (1 : ℝ)])
  have hlift : ∀ (f : C₀(ℝ, ℝ)), (∀ t, 0 < f t) → (∀ t, M < |t| → f t ≤ η_u) →
      ∀ t, M < |t| → C_unif * f t ^ κ_min ≤ δ := fun f hf_pos hle t ht => by
    have h1 := Real.rpow_le_rpow (hf_pos t).le (hle t ht) hκ.le
    dsimp only [η_u] at h1
    rw [← Real.rpow_mul (div_pos hδ hC).le, inv_mul_cancel₀ hκ.ne', Real.rpow_one] at h1
    calc C_unif * f t ^ κ_min ≤ C_unif * (δ / C_unif) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = δ := mul_div_cancel₀ _ hC.ne'
  refine ⟨M, hM_pos, hlift (proj p₀) (hpos p₀ hp₀)
    (fun t ht => (hx0_small t ht).le.trans (half_le_self hηu_pos.le)), ?_⟩
  have hdist_ev : ∀ᶠ p in 𝓝 p₀, dist (proj p) (proj p₀) < η_u / 2 :=
    Metric.tendsto_nhds.mp hcont.continuousAt.tendsto (η_u / 2) (half_pos hηu_pos)
  filter_upwards [nhdsWithin_le_nhds hdist_ev, self_mem_nhdsWithin] with p hp_dist hp_mem
  refine hlift (proj p) (hpos p hp_mem) fun t ht => ?_
  have hpt : |proj p t - proj p₀ t| < η_u / 2 := (c0_abs_sub_le_dist _ _ t).trans_lt hp_dist
  linarith [(abs_lt.mp hpt).2, hx0_small t ht]

private lemma representsGen_radialOfFiber_logConj_adj {n : ℕ} (E : Exponents n) (ho : E.α ≤ 2)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (hdec : StrictAntiOn (SecantSpectrum.unroll (E.a - E.β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll (E.b - E.γ) x.2) (Ioi 0)) :
    Compactness.RepresentsGen ((logConjOfFiber E ho hx hdec)†)
      (fun t y => x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) * x.2 t ^ ((E.Q - 1) / 2)) := by
  unfold logConjOfFiber
  dsimp only
  let D := radialOfFiber E ho hx hdec
  let M := ∫ t, x.1 t ^ (E.P + 1)
  let hM := (fiber_regular_and_energy E hx).2.2.2.2.2.2.1
  let U : Riesz.L2 D.μ ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    logWeightEquiv (u := x.1) (P := E.P) (M := M) hx.2.1.pos hM
  let V : Riesz.L2 D.ν ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    logWeightEquiv (u := x.2) (P := E.Q) (M := M) hx.2.2.1.pos hM
  change Compactness.RepresentsGen (((Compactness.isoCLM U).comp (D.C.comp (Compactness.isoCLM V.symm)))†) _
  rw [Compactness.adjoint_iso_conj U V D.C]
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  let w₁ : ℝ → ℝ := fun t => TailsAndChart.power (E.P + 1) x.1 t / M
  let w₂ : ℝ → ℝ := fun y => TailsAndChart.power (E.Q + 1) x.2 y / M
  have hw₁_m : Measurable w₁ := (x.1.continuous.measurable.pow_const _).div_const M
  have hw₂_m : Measurable w₂ := (x.2.continuous.measurable.pow_const _).div_const M
  have hw₁_pos : ∀ t, 0 < w₁ t := fun t => div_pos (Real.rpow_pos_of_pos (hx1_pos t) _) hM
  have hw₂_pos : ∀ y, 0 < w₂ y := fun y => div_pos (Real.rpow_pos_of_pos (hx2_pos y) _) hM
  have hswap_m : Measurable (Function.uncurry (Function.swap D.K)) := D.measurable.comp measurable_swap
  have h1 := representsGen_expPull_conj (μ₀ := volume.withDensity fun y => ENNReal.ofReal (w₂ y))
    (ν₀ := volume.withDensity fun t => ENNReal.ofReal (w₁ t)) hswap_m (TailsAndChart.adjoint_probability D)
  have h2 := Compactness.representsGen_lpWeightEquiv_conj (base₁ := volume) (base₂ := volume)
    hw₂_m hw₂_pos hw₁_m hw₁_pos h1
  have hclm_eq : (Compactness.isoCLM V).comp ((D.C†).comp (Compactness.isoCLM U.symm)) =
      (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₂_m hw₂_pos)).comp
        (((Compactness.isoCLM (expPullEquiv _)).comp
          ((D.C†).comp (Compactness.isoCLM (expPullEquiv _).symm))).comp
          (Compactness.isoCLM (Compactness.lpWeightEquiv (base := volume) hw₁_m hw₁_pos).symm)) := by
    ext g; rfl
  rw [hclm_eq]
  intro g
  filter_upwards [h2 g] with t ⟨hint, heq⟩
  have hker_ae : (fun y : ℝ => Real.sqrt (w₂ t) * Function.swap D.K (Real.exp t) (Real.exp y) * Real.sqrt (w₁ y) * g y) =ᵐ[volume]
      fun y : ℝ => x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) * x.2 t ^ ((E.Q - 1) / 2) * g y := by
    filter_upwards [volume.ae_ne t] with y hyt
    congr 1
    change Real.sqrt (w₂ t) * fiberKernel E x (Real.exp y) (Real.exp t) * Real.sqrt (w₁ y) = _
    rw [fiberKernel_exp E x hyt]
    have hs1 : Real.sqrt (w₁ y) = x.1 y ^ ((E.P + 1) / 2) / Real.sqrt M := by
      dsimp only [w₁, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx1_pos y) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx1_pos y).le, mul_one_div]
    have hs2 : Real.sqrt (w₂ t) = x.2 t ^ ((E.Q + 1) / 2) / Real.sqrt M := by
      dsimp only [w₂, TailsAndChart.power]
      rw [Real.sqrt_div (Real.rpow_pos_of_pos (hx2_pos t) _).le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hx2_pos t).le, mul_one_div]
    have hdiv1 : x.1 y ^ ((E.P + 1) / 2) / x.1 y = x.1 y ^ ((E.P - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx1_pos y).ne']; congr 1; ring
    have hdiv2 : x.2 t ^ ((E.Q + 1) / 2) / x.2 t = x.2 t ^ ((E.Q - 1) / 2) := by
      rw [← Real.rpow_sub_one (hx2_pos t).ne']; congr 1; ring
    rw [hs1, hs2]
    have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
    calc x.2 t ^ ((E.Q + 1) / 2) / Real.sqrt M *
          (M * (cylOfExponents E).G (y - t) / (x.1 y * x.2 t)) *
          (x.1 y ^ ((E.P + 1) / 2) / Real.sqrt M)
        = (M / (Real.sqrt M * Real.sqrt M)) * (x.1 y ^ ((E.P + 1) / 2) / x.1 y) *
            (cylOfExponents E).G (y - t) * (x.2 t ^ ((E.Q + 1) / 2) / x.2 t) := by ring
      _ = x.1 y ^ ((E.P - 1) / 2) * (cylOfExponents E).G (y - t) *
            x.2 t ^ ((E.Q - 1) / 2) := by
            rw [hsqM, div_self hM.ne', one_mul, hdiv1, hdiv2]
  exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩

private lemma path_L_fwd_unif_sepRegion {n : ℕ} (e : Exponents n)
    {M_sup : ℝ} (hM_sup_ge1 : 1 ≤ M_sup)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (h H M : ℝ) (hh0 : 0 < h) (hhH : h < H) (hM0 : 0 < M) (η : ℝ) (hη : 0 < η) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s₀, x₀), ∀ q ∈ Compactness.sepRegion h H M,
      |p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2) * (pathCylinder e p.1.1).G (q.1 - q.2) *
          p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) -
       x₀.1 q.1 ^ (((pathExponents e s₀).P - 1) / 2) * (pathCylinder e s₀.1).G (q.1 - q.2) *
          x₀.2 q.2 ^ (((pathExponents e s₀).Q - 1) / 2)| ≤ η := by
  intro sol
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let ω := (volume : Measure (Space n)).toSphere.real univ
  have hH0 : 0 < H := hh0.trans hhH
  let R : ℝ := M + H
  have hR0 : 0 < R := by linarith
  obtain ⟨t₁, _, ht₁_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by linarith, hR0.le⟩ x₀.1.continuous.continuousOn
  obtain ⟨t₂, _, ht₂_min⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by linarith, hR0.le⟩ x₀.2.continuous.continuousOn
  let m₀ : ℝ := min (x₀.1 t₁) (x₀.2 t₂)
  have hm₀_pos : 0 < m₀ := lt_min (hx₀.2.1.pos t₁) (hx₀.2.2.1.pos t₂)
  have h1h : 0 < 1 - Real.exp (-h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0))
  let Ang_max : ℝ := ω * (1 - Real.exp (-h)) ^ (-l)
  have hAng_pos : 0 < Ang_max := mul_pos (surface_real_univ_pos hn) (Real.rpow_pos_of_pos h1h _)
  have hang_le : ∀ w : ℝ, h ≤ |w| → MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) ≤ Ang_max := fun w hw => by
    have h1 : Real.exp (-|w|) ≤ Real.exp (-h) := Real.exp_le_exp.mpr (neg_le_neg hw)
    have h2 := (angularMass_bounds he hl (Real.exp_pos _).le (h1.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0)))).2
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1h (by linarith) (neg_nonpos.mpr hl.le))
      (surface_real_univ_pos hn).le)
  have hP_cont := (pathCylinder_continuous_params e).2.2.1
  have hQ_cont := (pathCylinder_continuous_params e).2.2.2
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let P₀ := (pathExponents e s₀).P
  let Q₀ := (pathExponents e s₀).Q
  let A₀ := (pathCylinder e s₀.1).A
  let B₀ := (pathCylinder e s₀.1).B
  have hpow_unif : ∀ (r₀ : ℝ) (f₀ : C₀(ℝ, ℝ)), (∀ t ∈ Icc (-R) R, m₀ ≤ f₀ t ∧ f₀ t ≤ M_sup) →
      ∀ ε > 0, ∃ δ_f > 0, ∃ δ_r > 0, ∀ (f : C₀(ℝ, ℝ)) (r : ℝ),
        dist f f₀ < δ_f → |r - r₀| < δ_r →
          ∀ t ∈ Icc (-R) R, |f t ^ r - f₀ t ^ r₀| ≤ ε := fun r₀ f₀ hf₀ ε hε => by
    let K_box : Set (ℝ × ℝ) := Icc (m₀ / 2) (M_sup + 1) ×ˢ Icc (r₀ - 1) (r₀ + 1)
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    have hcont_pow : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ q.2) K_box := by
      intro q hq
      exact (ContinuousAt.rpow continuousAt_fst continuousAt_snd (Or.inl (by linarith [hq.1.1]))).continuousWithinAt
    have hunif_pow := hK_comp.uniformContinuousOn_of_continuous hcont_pow
    rw [Metric.uniformContinuousOn_iff] at hunif_pow
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif_pow ε hε
    refine ⟨min (m₀ / 2) (min 1 δ), lt_min (half_pos hm₀_pos) (lt_min zero_lt_one hδ_pos),
      min 1 δ, lt_min zero_lt_one hδ_pos, fun f r hff hrr t ht => ?_⟩
    have hft_dist : |f t - f₀ t| < min (m₀ / 2) (min 1 δ) := (c0_abs_sub_le_dist f f₀ t).trans_lt hff
    have h1 : (f t, r) ∈ K_box := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [(abs_lt.mp (hft_dist.trans_le (min_le_left _ _))).1, (hf₀ t ht).1]
      · linarith [(abs_lt.mp (hft_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2, (hf₀ t ht).2]
      · linarith [(abs_lt.mp (hrr.trans_le (min_le_left _ _))).1]
      · linarith [(abs_lt.mp (hrr.trans_le (min_le_left _ _))).2]
    have h2 : (f₀ t, r₀) ∈ K_box :=
      ⟨⟨by linarith [(hf₀ t ht).1], by linarith [(hf₀ t ht).2]⟩, ⟨by linarith, by linarith⟩⟩
    have hdist : dist (f t, r) (f₀ t, r₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hft_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        hrr.trans_le (min_le_right _ _)⟩
    exact (Real.dist_eq _ _ ▸ hδ (f t, r) h1 (f₀ t, r₀) h2 hdist).le
  let B_pow : ℝ := max (M_sup + 1) (m₀ / 2)⁻¹ ^ (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1) + 1
  have hBp_pos : 0 < B_pow := by positivity
  let B_G : ℝ := Ang_max + 1
  have hBG_pos : 0 < B_G := by positivity
  let ε_step : ℝ := η / (3 * (B_pow * B_G * B_pow + 1))
  have hεs_pos : 0 < ε_step := by positivity
  obtain ⟨δ_f1, hδf1, δ_r1, hδr1, hpow1⟩ := hpow_unif ((P₀ - 1) / 2) x₀.1
    (fun t ht => ⟨(min_le_left _ _).trans (ht₁_min ht), (hsup_all s₀ x₀ hx₀ t).1⟩) (min 1 ε_step) (lt_min zero_lt_one hεs_pos)
  obtain ⟨δ_f2, hδf2, δ_r2, hδr2, hpow2⟩ := hpow_unif ((Q₀ - 1) / 2) x₀.2
    (fun t ht => ⟨(min_le_right _ _).trans (ht₂_min ht), (hsup_all s₀ x₀ hx₀ t).2⟩) (min 1 ε_step) (lt_min zero_lt_one hεs_pos)
  have hG_unif : ∀ᶠ s in 𝓝 s₀, ∀ w : ℝ, h ≤ |w| → |w| ≤ H →
      |(pathCylinder e s.1).G w - (pathCylinder e s₀.1).G w| ≤ ε_step := by
    have hA_ev : ∀ᶠ s in 𝓝 s₀, |(pathCylinder e s.1).A - A₀| < ε_step / (2 * H * Ang_max + 1) :=
      Metric.tendsto_nhds.mp hA_cont.continuousAt.tendsto _ (by positivity)
    have hB_ev : ∀ᶠ s in 𝓝 s₀, |(pathCylinder e s.1).B - B₀| < ε_step / (2 * H * Ang_max + 1) :=
      Metric.tendsto_nhds.mp hB_cont.continuousAt.tendsto _ (by positivity)
    filter_upwards [hA_ev, hB_ev] with s hAs hBs w hwh hwH
    change |Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) *
        MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) -
      Real.exp (-B₀ * max w 0 - A₀ * max (-w) 0) *
        MovingPlanes.angularMass l e₀ (Real.exp (-|w|))| ≤ ε_step
    have hang_nn : 0 ≤ MovingPlanes.angularMass l e₀ (Real.exp (-|w|)) :=
      integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← sub_mul, abs_mul, abs_of_nonneg hang_nn]
    have hexp_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := fun a b ha hb => by
      have h1 : ∀ u v : ℝ, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := fun u v huv hv0 => by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
          (s := Iic (0 : ℝ)) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
          (fun z hz => by rw [Real.norm_of_nonneg (Real.exp_pos z).le]; exact Real.exp_le_one_iff.mpr hz)
          (convex_Iic 0) (huv.trans hv0) hv0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
          abs_of_nonneg (sub_nonneg.mpr huv)] at hmv
        exact hmv
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm (Real.exp a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
          abs_of_nonneg (sub_nonneg.mpr hab)]
        exact h1 a b hab hb
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
        exact h1 b a hba ha
    have ha_le0 : -(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0 ≤ 0 := by
      have hApos := pathA_pos e s.2; have hBpos := pathB_pos e s.2
      change -(pathB e s.1) * max w 0 - pathA e s.1 * max (-w) 0 ≤ 0
      nlinarith [le_max_right w 0, le_max_right (-w) 0]
    have hb_le0 : -B₀ * max w 0 - A₀ * max (-w) 0 ≤ 0 := by
      have hApos := pathA_pos e s₀.2; have hBpos := pathB_pos e s₀.2
      change -(pathB e s₀.1) * max w 0 - pathA e s₀.1 * max (-w) 0 ≤ 0
      nlinarith [le_max_right w 0, le_max_right (-w) 0]
    have hdiff_exp : |Real.exp (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) -
        Real.exp (-B₀ * max w 0 - A₀ * max (-w) 0)| ≤
        (|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H := by
      refine (hexp_lip _ _ ha_le0 hb_le0).trans ?_
      have hrew : (-(pathCylinder e s.1).B * max w 0 - (pathCylinder e s.1).A * max (-w) 0) -
          (-B₀ * max w 0 - A₀ * max (-w) 0) =
          -((pathCylinder e s.1).B - B₀) * max w 0 - ((pathCylinder e s.1).A - A₀) * max (-w) 0 := by ring
      rw [hrew]
      have hmw1 : max w 0 ≤ H := max_le ((le_abs_self w).trans hwH) hH0.le
      have hmw2 : max (-w) 0 ≤ H := max_le ((neg_le_abs w).trans hwH) hH0.le
      calc |-((pathCylinder e s.1).B - B₀) * max w 0 - ((pathCylinder e s.1).A - A₀) * max (-w) 0|
          ≤ |-((pathCylinder e s.1).B - B₀) * max w 0| + |((pathCylinder e s.1).A - A₀) * max (-w) 0| := abs_sub _ _
        _ = |(pathCylinder e s.1).B - B₀| * max w 0 + |(pathCylinder e s.1).A - A₀| * max (-w) 0 := by
            rw [abs_mul, abs_neg, abs_of_nonneg (le_max_right w 0), abs_mul, abs_of_nonneg (le_max_right (-w) 0)]
        _ ≤ |(pathCylinder e s.1).B - B₀| * H + |(pathCylinder e s.1).A - A₀| * H := by gcongr
        _ = (|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H := by ring
    calc _ ≤ ((|(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀|) * H) * Ang_max :=
          mul_le_mul hdiff_exp (hang_le w hwh) hang_nn
            (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hH0.le)
      _ ≤ ((ε_step / (2 * H * Ang_max + 1) + ε_step / (2 * H * Ang_max + 1)) * H) * Ang_max := by
          have hsum : |(pathCylinder e s.1).B - B₀| + |(pathCylinder e s.1).A - A₀| ≤
              ε_step / (2 * H * Ang_max + 1) + ε_step / (2 * H * Ang_max + 1) := by linarith [hAs, hBs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hH0.le) hAng_pos.le
      _ = ε_step * ((2 * H * Ang_max) / (2 * H * Ang_max + 1)) := by ring
      _ ≤ ε_step * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hεs_pos.le
      _ = ε_step := mul_one _
  have hP_ev : ∀ᶠ s in 𝓝 s₀, |((pathExponents e s).P - 1) / 2 - (P₀ - 1) / 2| < δ_r1 := by
    have hc : ContinuousAt (fun s : Segment => ((pathExponents e s).P - 1) / 2) s₀ := by
      have h0 : ContinuousAt (fun s : Segment => ((pathCylinder e s.1).P - 1) / 2) s₀ :=
        ((hP_cont.continuousAt (x := s₀)).sub continuousAt_const).div_const 2
      exact h0.congr (Eventually.of_forall fun s => by change _ = ((pathExponents e s).P - 1) / 2; rw [pathExponents_P]; rfl)
    exact Metric.tendsto_nhds.mp hc.tendsto δ_r1 hδr1
  have hQ_ev : ∀ᶠ s in 𝓝 s₀, |((pathExponents e s).Q - 1) / 2 - (Q₀ - 1) / 2| < δ_r2 := by
    have hc : ContinuousAt (fun s : Segment => ((pathExponents e s).Q - 1) / 2) s₀ := by
      have h0 : ContinuousAt (fun s : Segment => ((pathCylinder e s.1).Q - 1) / 2) s₀ :=
        ((hQ_cont.continuousAt (x := s₀)).sub continuousAt_const).div_const 2
      exact h0.congr (Eventually.of_forall fun s => by change _ = ((pathExponents e s).Q - 1) / 2; rw [pathExponents_Q]; rfl)
    exact Metric.tendsto_nhds.mp hc.tendsto δ_r2 hδr2
  have hf1_ev : ∀ᶠ x : TailsAndChart.Fields in 𝓝 x₀, dist x.1 x₀.1 < δ_f1 :=
    Metric.tendsto_nhds.mp continuous_fst.continuousAt.tendsto δ_f1 hδf1
  have hf2_ev : ∀ᶠ x : TailsAndChart.Fields in 𝓝 x₀, dist x.2 x₀.2 < δ_f2 :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt.tendsto δ_f2 hδf2
  have hnbhd : ∀ᶠ p : Segment × TailsAndChart.Fields in 𝓝 (s₀, x₀),
      |((pathExponents e p.1).P - 1) / 2 - (P₀ - 1) / 2| < δ_r1 ∧
      |((pathExponents e p.1).Q - 1) / 2 - (Q₀ - 1) / 2| < δ_r2 ∧
      (∀ w : ℝ, h ≤ |w| → |w| ≤ H → |(pathCylinder e p.1.1).G w - (pathCylinder e s₀.1).G w| ≤ ε_step) ∧
      dist p.2.1 x₀.1 < δ_f1 ∧ dist p.2.2 x₀.2 < δ_f2 := by
    have h1 := (continuous_fst.continuousAt (x := (s₀, x₀))).eventually (hP_ev.and (hQ_ev.and hG_unif))
    have h2 := (continuous_snd.continuousAt (x := (s₀, x₀))).eventually (hf1_ev.and hf2_ev)
    exact (h1.and h2).mono fun p ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  filter_upwards [nhdsWithin_le_nhds hnbhd, self_mem_nhdsWithin] with p ⟨hPr, hQr, hGs, hf1, hf2⟩ hp_mem
  have hps : p.2 ∈ sol p.1 := hp_mem
  intro q hq
  have hq1_mem : q.1 ∈ Icc (-R) R := abs_le.mp (hq.1.trans (by linarith [hh0, hhH]))
  have hq2_mem : q.2 ∈ Icc (-R) R := abs_le.mp (by
    calc |q.2| = |q.1 - (q.1 - q.2)| := by ring_nf
      _ ≤ |q.1| + |q.1 - q.2| := abs_sub _ _
      _ ≤ M + H := add_le_add hq.1 hq.2.2)
  have hd1 : |p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2) - x₀.1 q.1 ^ ((P₀ - 1) / 2)| ≤ min 1 ε_step :=
    hpow1 p.2.1 _ hf1 hPr q.1 hq1_mem
  have hd2 : |p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) - x₀.2 q.2 ^ ((Q₀ - 1) / 2)| ≤ min 1 ε_step :=
    hpow2 p.2.2 _ hf2 hQr q.2 hq2_mem
  have hdG : |(pathCylinder e p.1.1).G (q.1 - q.2) - (pathCylinder e s₀.1).G (q.1 - q.2)| ≤ ε_step :=
    hGs (q.1 - q.2) hq.2.1 hq.2.2
  have hpow_le_B : ∀ (a r : ℝ), m₀ ≤ a → a ≤ M_sup → |r| ≤ max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| →
      a ^ r ≤ B_pow - 1 := fun a r ha1 ha2 hr => by
    have ha_pos : 0 < a := hm₀_pos.trans_le ha1
    let base := max (M_sup + 1) (m₀ / 2)⁻¹
    have hbase1 : 1 ≤ base := (by linarith : (1 : ℝ) ≤ M_sup + 1).trans (le_max_left _ _)
    have ha_le : a ≤ base := (by linarith : a ≤ M_sup + 1).trans (le_max_left _ _)
    have hainv_le : a⁻¹ ≤ base :=
      (inv_anti₀ (half_pos hm₀_pos) (by linarith : m₀ / 2 ≤ a)).trans (le_max_right _ _)
    have hbd : a ^ r ≤ base ^ |r| := by
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0]; exact Real.rpow_le_rpow ha_pos.le ha_le hr0
      · rw [abs_of_nonpos hr0]
        have : a ^ r = (a⁻¹) ^ (-r) := by rw [Real.inv_rpow ha_pos.le, ← Real.rpow_neg ha_pos.le, neg_neg]
        rw [this]
        exact Real.rpow_le_rpow (inv_pos.mpr ha_pos).le hainv_le (neg_nonneg.mpr hr0)
    calc a ^ r ≤ base ^ |r| := hbd
      _ ≤ base ^ (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
      _ = B_pow - 1 := by dsimp only [B_pow, base]; ring
  have hu0_bd : x₀.1 q.1 ^ ((P₀ - 1) / 2) ≤ B_pow - 1 :=
    hpow_le_B _ _ ((min_le_left _ _).trans (ht₁_min hq1_mem)) (hsup_all s₀ x₀ hx₀ q.1).1 (le_max_left _ _)
  have hv0_bd : x₀.2 q.2 ^ ((Q₀ - 1) / 2) ≤ B_pow - 1 :=
    hpow_le_B _ _ ((min_le_right _ _).trans (ht₂_min hq2_mem)) (hsup_all s₀ x₀ hx₀ q.2).2 (le_max_right _ _)
  have hv_bd : p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2) ≤ B_pow := by
    linarith [(abs_le.mp (hd2.trans (min_le_left _ _))).2, hv0_bd]
  have hG_bd : (pathCylinder e p.1.1).G (q.1 - q.2) ≤ B_G := by
    change Real.exp _ * MovingPlanes.angularMass l e₀ (Real.exp (-|q.1 - q.2|)) ≤ Ang_max + 1
    have hexp1 : Real.exp (-(pathCylinder e p.1.1).B * max (q.1 - q.2) 0 - (pathCylinder e p.1.1).A * max (-(q.1 - q.2)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hApos := pathA_pos e p.1.2; have hBpos := pathB_pos e p.1.2
      change -(pathB e p.1.1) * max (q.1 - q.2) 0 - pathA e p.1.1 * max (-(q.1 - q.2)) 0 ≤ 0
      nlinarith [le_max_right (q.1 - q.2) 0, le_max_right (-(q.1 - q.2)) 0]
    calc _ ≤ 1 * Ang_max := mul_le_mul hexp1 (hang_le _ hq.2.1)
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ Ang_max + 1 := by linarith
  have hG0_bd : (pathCylinder e s₀.1).G (q.1 - q.2) ≤ B_G := by
    change Real.exp _ * MovingPlanes.angularMass l e₀ (Real.exp (-|q.1 - q.2|)) ≤ Ang_max + 1
    have hexp1 : Real.exp (-(pathCylinder e s₀.1).B * max (q.1 - q.2) 0 - (pathCylinder e s₀.1).A * max (-(q.1 - q.2)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hApos := pathA_pos e s₀.2; have hBpos := pathB_pos e s₀.2
      change -(pathB e s₀.1) * max (q.1 - q.2) 0 - pathA e s₀.1 * max (-(q.1 - q.2)) 0 ≤ 0
      nlinarith [le_max_right (q.1 - q.2) 0, le_max_right (-(q.1 - q.2)) 0]
    calc _ ≤ 1 * Ang_max := mul_le_mul hexp1 (hang_le _ hq.2.1)
          (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ Ang_max + 1 := by linarith
  set a := p.2.1 q.1 ^ (((pathExponents e p.1).P - 1) / 2)
  set b := (pathCylinder e p.1.1).G (q.1 - q.2)
  set c := p.2.2 q.2 ^ (((pathExponents e p.1).Q - 1) / 2)
  set a₀ := x₀.1 q.1 ^ ((P₀ - 1) / 2)
  set b₀ := (pathCylinder e s₀.1).G (q.1 - q.2)
  set c₀ := x₀.2 q.2 ^ ((Q₀ - 1) / 2)
  have ha0_nn : 0 ≤ a₀ := (Real.rpow_pos_of_pos (hx₀.2.1.pos _) _).le
  have hb_nn : 0 ≤ b := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  have hb0_nn : 0 ≤ b₀ := MovingPlanes.sphericalLag_nonneg _ _ _ _ _
  have hc_nn : 0 ≤ c := (Real.rpow_pos_of_pos (hps.2.2.1.pos _) _).le
  have htel : a * b * c - a₀ * b₀ * c₀ =
      (a - a₀) * b * c + a₀ * (b - b₀) * c + a₀ * b₀ * (c - c₀) := by ring
  rw [htel]
  have hterm1 : |(a - a₀) * b * c| ≤ ε_step * B_G * B_pow := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb_nn, abs_of_nonneg hc_nn]
    exact mul_le_mul (mul_le_mul (hd1.trans (min_le_right _ _)) hG_bd hb_nn hεs_pos.le) hv_bd hc_nn (by positivity)
  have hterm2 : |a₀ * (b - b₀) * c| ≤ B_pow * ε_step * B_pow := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0_nn, abs_of_nonneg hc_nn]
    exact mul_le_mul (mul_le_mul (by linarith : a₀ ≤ B_pow) hdG (abs_nonneg _) hBp_pos.le) hv_bd hc_nn (by positivity)
  have hterm3 : |a₀ * b₀ * (c - c₀)| ≤ B_pow * B_G * ε_step := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0_nn, abs_of_nonneg hb0_nn]
    exact mul_le_mul (mul_le_mul (by linarith : a₀ ≤ B_pow) hG0_bd hb0_nn hBp_pos.le) (hd2.trans (min_le_right _ _))
      (abs_nonneg _) (by positivity)
  have htot : |(a - a₀) * b * c + a₀ * (b - b₀) * c + a₀ * b₀ * (c - c₀)| ≤
      ε_step * (3 * (B_pow * B_G * B_pow + 1)) := by
    have htri1 := abs_add_le ((a - a₀) * b * c + a₀ * (b - b₀) * c) (a₀ * b₀ * (c - c₀))
    have htri2 := abs_add_le ((a - a₀) * b * c) (a₀ * (b - b₀) * c)
    have hBp1 : 1 ≤ B_pow := by
      dsimp only [B_pow]
      have hbase_nn : 0 ≤ max (M_sup + 1) (m₀ / 2)⁻¹ := (by linarith : (0 : ℝ) ≤ M_sup + 1).trans (le_max_left _ _)
      linarith [Real.rpow_nonneg hbase_nn (max |((P₀ - 1) / 2)| |((Q₀ - 1) / 2)| + 1)]
    have hBG1 : 1 ≤ B_G := by dsimp only [B_G]; linarith
    have ht1 : ε_step * B_G * B_pow ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_G * B_pow ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : 1 * (B_G * B_pow) ≤ B_pow * (B_G * B_pow) :=
          mul_le_mul_of_nonneg_right hBp1 (mul_nonneg hBG_pos.le hBp_pos.le)
        linarith
      calc ε_step * B_G * B_pow = ε_step * (B_G * B_pow) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    have ht2 : B_pow * ε_step * B_pow ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_pow * B_pow ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : 1 * (B_pow * B_pow) ≤ B_G * (B_pow * B_pow) :=
          mul_le_mul_of_nonneg_right hBG1 (mul_nonneg hBp_pos.le hBp_pos.le)
        linarith
      calc B_pow * ε_step * B_pow = ε_step * (B_pow * B_pow) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    have ht3 : B_pow * B_G * ε_step ≤ ε_step * (B_pow * B_G * B_pow + 1) := by
      have hle : B_pow * B_G ≤ B_pow * B_G * B_pow + 1 := by
        have h1 : (B_pow * B_G) * 1 ≤ (B_pow * B_G) * B_pow :=
          mul_le_mul_of_nonneg_left hBp1 (mul_nonneg hBp_pos.le hBG_pos.le)
        linarith
      calc B_pow * B_G * ε_step = ε_step * (B_pow * B_G) := by ring
        _ ≤ ε_step * (B_pow * B_G * B_pow + 1) := mul_le_mul_of_nonneg_left hle hεs_pos.le
    linarith
  exact htot.trans_eq (by dsimp only [ε_step]; field_simp [show (3 : ℝ) * (B_pow * B_G * B_pow + 1) ≠ 0 by positivity])

private lemma path_S_op_tendsto_P {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    {M_sup c_low : ℝ} (hM_sup_ge1 : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t)
    (S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)))
    (L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ)
    (hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2))
    (hrep_fwd : ∀ p, Compactness.RepresentsGen (S_op p) (L_fwd p))
    (hLm_fwd : ∀ p, Measurable (Function.uncurry (L_fwd p)))
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hP1 : 1 < (pathExponents e s₀).P)
    (hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η) :
    Tendsto S_op
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 (S_op (s₀, x₀))) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  have hQ0_pos : 0 < (pathExponents e s₀).Q := (Riesz.steinWeiss (pathExponents e s₀).admissible).Q_pos
  have hPQ0 := (pathExponents e s₀).product
  have hA0_pos : 0 < (pathCylinder e s₀.1).A := pathA_pos e s₀.2
  have hB0_pos : 0 < (pathCylinder e s₀.1).B := pathB_pos e s₀.2
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let θ₀ : ℝ := max (1 - (pathExponents e s₀).Q) 0 / 2
  let κ₀ : ℝ := ((pathExponents e s₀).P - 1) / 2 - (pathExponents e s₀).P * θ₀
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀, θ₀]
    rcases le_total 1 (pathExponents e s₀).Q with h1Q | hQ1
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  let κ_min : ℝ := κ₀ / 2
  let κ_max : ℝ := κ₀ + 1
  let Q_max : ℝ := (pathExponents e s₀).Q + 1
  let A_min : ℝ := (pathCylinder e s₀.1).A / 4
  let B_min : ℝ := (pathCylinder e s₀.1).B / 4
  have hκmin_pos : 0 < κ_min := half_pos hκ₀_pos
  have hAmin_pos : 0 < A_min := div_pos hA0_pos (by norm_num)
  have hBmin_pos : 0 < B_min := div_pos hB0_pos (by norm_num)
  let Φ : ℝ → ℝ := MovingPlanes.sphericalLag l A_min B_min e₀
  have hΦ_nn : ∀ w, 0 ≤ Φ w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hΦ_int : Integrable Φ volume := TailsAndChart.spherical_subcritical he hl hln hAmin_pos hBmin_pos
  have hC₂_ge : 1 ≤ C₂ := (fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)).2.2.1
  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup_ge1
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂_ge
  let C_unif : ℝ := M_sup ^ ((Q_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)
  have hCunif_pos : 0 < C_unif := by positivity
  let U_fn : Segment × TailsAndChart.Fields → ℝ → ℝ := fun p t => C_unif * p.2.1 t ^ κ_min
  let C_U : ℝ := C_unif * M_sup ^ κ_min
  have hCU_pos : 0 < C_U := by positivity
  have hθ_cont : Continuous (fun s : Segment => max (1 - (pathExponents e s).Q) 0 / 2) :=
    ((continuous_const.sub hQ_cont).max continuous_const).div_const 2
  have hκ_cont : Continuous (fun s : Segment => ((pathExponents e s).P - 1) / 2 -
      (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2)) :=
    ((hP_cont.sub continuous_const).div_const 2).sub (hP_cont.mul hθ_cont)
  have hθ₀_lt : θ₀ < 1 / 2 := by
    have : max (1 - (pathExponents e s₀).Q) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ₀]; linarith
  have hAmin_lt : A_min < (1 - θ₀) * (pathCylinder e s₀.1).A := by
    calc A_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).A := by dsimp only [A_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).A := mul_lt_mul_of_pos_right (by linarith) hA0_pos
  have hBmin_lt : B_min < (1 - θ₀) * (pathCylinder e s₀.1).B := by
    calc B_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).B := by dsimp only [B_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).B := mul_lt_mul_of_pos_right (by linarith) hB0_pos
  have hnbhd_s : ∀ᶠ s in 𝓝 s₀,
      1 < (pathExponents e s).P ∧ (pathExponents e s).Q ≤ Q_max ∧
      κ_min ≤ ((pathExponents e s).P - 1) / 2 - (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2) ∧
      ((pathExponents e s).P - 1) / 2 - (pathExponents e s).P * (max (1 - (pathExponents e s).Q) 0 / 2) ≤ κ_max ∧
      A_min ≤ (1 - max (1 - (pathExponents e s).Q) 0 / 2) * (pathCylinder e s.1).A ∧
      B_min ≤ (1 - max (1 - (pathExponents e s).Q) 0 / 2) * (pathCylinder e s.1).B := by
    have h1 := hP_cont.continuousAt.eventually (lt_mem_nhds hP1)
    have h2 := hQ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : (pathExponents e s₀).Q < Q_max))
    have h3 := hκ_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hκ₀_pos))
    have h4 := hκ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : κ₀ < κ_max))
    have h5 := ((continuous_const.sub hθ_cont).mul hA_cont).continuousAt.eventually (lt_mem_nhds hAmin_lt)
    have h6 := ((continuous_const.sub hθ_cont).mul hB_cont).continuousAt.eventually (lt_mem_nhds hBmin_lt)
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs1 hs2 hs3 hs4 hs5 hs6
    exact ⟨hs1, hs2.le, hs3.le, hs4.le, hs5.le, hs6.le⟩
  have hdom₀ : ∀ t y, |L_fwd (s₀, x₀) t y| ≤ U_fn (s₀, x₀) t * Φ (t - y) := fun t y => by
    rw [hL_eq (s₀, x₀) hx₀ t y]
    have hcb := fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
    have hcr := hcross_all s₀ x₀ hx₀
    exact unif_majorant_pointwise hP1 hQ0_pos hPQ0 (by dsimp only [Q_max]; linarith) hM_sup_ge1
      hc_low_pos hc_low_le1 hC₂_ge hκmin_pos (half_le_self hκ₀_pos.le)
      (by dsimp only [κ_max, κ₀, θ₀]; linarith) hAmin_lt.le hBmin_lt.le
      hx₀.2.1.pos hx₀.2.2.1.pos (fun t => (hsup_all s₀ x₀ hx₀ t).1) (fun s => (hsup_all s₀ x₀ hx₀ s).2)
      (fun t => (hcr t).2) (fun t y => by
        have hα : (pathExponents e s₀).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.2 t y) t y
  have hU₀_le : ∀ t, U_fn (s₀, x₀) t ≤ C_U := fun t =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx₀.2.1.pos t).le (hsup_all s₀ x₀ hx₀ t).1 hκmin_pos.le) hCunif_pos.le
  have hdom : ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
      (∀ t y, |L_fwd p t y| ≤ U_fn p t * Φ (t - y)) ∧ (∀ t, U_fn p t ≤ C_U) := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hnbhd_s), self_mem_nhdsWithin]
      with p ⟨hPs1, hQs_le, hκs_ge, hκs_le, hAs_ge, hBs_ge⟩ hp_mem
    have hps : p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) := hp_mem
    have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
      rwa [cylOfExponents_pathExponents e p.1]
    have hcb := fiber_comparison_bounds (pathExponents e p.1) hx_cyl (hdec_all p.1 p.2 hx_cyl)
    have hcr := hcross_all p.1 p.2 hps
    refine ⟨fun t y => ?_, fun t => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hps.2.1.pos t).le (hsup_all p.1 p.2 hps t).1 hκmin_pos.le) hCunif_pos.le⟩
    rw [hL_eq p hps t y]
    exact unif_majorant_pointwise hPs1 (Riesz.steinWeiss (pathExponents e p.1).admissible).Q_pos
      (pathExponents e p.1).product hQs_le hM_sup_ge1 hc_low_pos hc_low_le1 hC₂_ge
      hκmin_pos hκs_ge hκs_le hAs_ge hBs_ge
      hps.2.1.pos hps.2.2.1.pos (fun t => (hsup_all p.1 p.2 hps t).1) (fun s => (hsup_all p.1 p.2 hps s).2)
      (fun t => (hcr t).2) (fun t y => by
        have hα : (pathExponents e p.1).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.2 t y) t y
  have hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U_fn (s₀, x₀) t ≤ δ) ∧
      (∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ t, M < |t| → U_fn p t ≤ δ) := fun δ hδ =>
    c0_vanish_of_pow (fun p : Segment × TailsAndChart.Fields => p.2.1)
      (continuous_fst.comp continuous_snd) (fun _ hp => hp.2.1.pos) hx₀ hCunif_pos hκmin_pos hδ
  exact Compactness.opNorm_tendsto_of_majorant_cuts hrep_fwd (hrep_fwd (s₀, x₀)) hLm_fwd (hLm_fwd (s₀, x₀))
    hΦ_nn hΦ_int hCU_pos hdom₀ hU₀_le hdom hvanish hunif_fwd

private lemma path_S_op_tendsto_Q {n : ℕ} (e : Exponents n)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    {M_sup c_low : ℝ} (hM_sup_ge1 : 1 ≤ M_sup) (hc_low_pos : 0 < c_low) (hc_low_le1 : c_low ≤ 1)
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (hcross_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) →
        ∀ t, c_low * x.2 t ^ (pathExponents e s).Q ≤ x.1 t ∧
             c_low * x.1 t ^ (pathExponents e s).P ≤ x.2 t)
    (S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)))
    (L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ)
    (hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2))
    (hrep_adj : ∀ p, Compactness.RepresentsGen ((S_op p)†) (fun t y => L_fwd p y t))
    (hLm_adj : ∀ p, Measurable (Function.uncurry (fun t y => L_fwd p y t)))
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hQ1 : 1 < (pathExponents e s₀).Q)
    (hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η) :
    Tendsto S_op
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 (S_op (s₀, x₀))) := by
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  let l := (n : ℝ) - e.α
  let e₀ := SecantSpectrum.standardPole n
  let C₂ := ((2 : ℝ) ^ l * ((n : ℝ) / ((n : ℝ) - l)) + 3 ^ l) * (2 : ℝ) ^ l
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  have hP0_pos : 0 < (pathExponents e s₀).P := (Riesz.steinWeiss (pathExponents e s₀).admissible).P_pos
  have hPQ0 : 1 < (pathExponents e s₀).Q * (pathExponents e s₀).P := by
    rw [mul_comm]; exact (pathExponents e s₀).product
  have hA0_pos : 0 < (pathCylinder e s₀.1).A := pathA_pos e s₀.2
  have hB0_pos : 0 < (pathCylinder e s₀.1).B := pathB_pos e s₀.2
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  have hA_cont := (pathCylinder_continuous_params e).1
  have hB_cont := (pathCylinder_continuous_params e).2.1
  let θ₀ : ℝ := max (1 - (pathExponents e s₀).P) 0 / 2
  let κ₀ : ℝ := ((pathExponents e s₀).Q - 1) / 2 - (pathExponents e s₀).Q * θ₀
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀, θ₀]
    rcases le_total 1 (pathExponents e s₀).P with h1P | hP1'
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  let κ_min : ℝ := κ₀ / 2
  let κ_max : ℝ := κ₀ + 1
  let P_max : ℝ := (pathExponents e s₀).P + 1
  let A_min : ℝ := (pathCylinder e s₀.1).A / 4
  let B_min : ℝ := (pathCylinder e s₀.1).B / 4
  have hκmin_pos : 0 < κ_min := half_pos hκ₀_pos
  have hAmin_pos : 0 < A_min := div_pos hA0_pos (by norm_num)
  have hBmin_pos : 0 < B_min := div_pos hB0_pos (by norm_num)
  let Φ : ℝ → ℝ := MovingPlanes.sphericalLag l B_min A_min e₀
  have hΦ_nn : ∀ w, 0 ≤ Φ w := MovingPlanes.sphericalLag_nonneg _ _ _ _
  have hΦ_int : Integrable Φ volume := TailsAndChart.spherical_subcritical he hl hln hBmin_pos hAmin_pos
  have hC₂_ge : 1 ≤ C₂ := (fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)).2.2.1
  have hM0 : 0 < M_sup := zero_lt_one.trans_le hM_sup_ge1
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂_ge
  let C_unif : ℝ := M_sup ^ ((P_max + 1) / 2) * C₂ * c_low⁻¹ * M_sup ^ (κ_max - κ_min)
  have hCunif_pos : 0 < C_unif := by positivity
  let U_fn : Segment × TailsAndChart.Fields → ℝ → ℝ := fun p t => C_unif * p.2.2 t ^ κ_min
  let C_U : ℝ := C_unif * M_sup ^ κ_min
  have hCU_pos : 0 < C_U := by positivity
  have hθ_cont : Continuous (fun s : Segment => max (1 - (pathExponents e s).P) 0 / 2) :=
    ((continuous_const.sub hP_cont).max continuous_const).div_const 2
  have hκ_cont : Continuous (fun s : Segment => ((pathExponents e s).Q - 1) / 2 -
      (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2)) :=
    ((hQ_cont.sub continuous_const).div_const 2).sub (hQ_cont.mul hθ_cont)
  have hθ₀_lt : θ₀ < 1 / 2 := by
    have : max (1 - (pathExponents e s₀).P) 0 < 1 := max_lt (by linarith) zero_lt_one
    dsimp only [θ₀]; linarith
  have hAmin_lt : A_min < (1 - θ₀) * (pathCylinder e s₀.1).A := by
    calc A_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).A := by dsimp only [A_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).A := mul_lt_mul_of_pos_right (by linarith) hA0_pos
  have hBmin_lt : B_min < (1 - θ₀) * (pathCylinder e s₀.1).B := by
    calc B_min = (1 / 4 : ℝ) * (pathCylinder e s₀.1).B := by dsimp only [B_min]; ring
      _ < (1 - θ₀) * (pathCylinder e s₀.1).B := mul_lt_mul_of_pos_right (by linarith) hB0_pos
  have hnbhd_s : ∀ᶠ s in 𝓝 s₀,
      1 < (pathExponents e s).Q ∧ (pathExponents e s).P ≤ P_max ∧
      κ_min ≤ ((pathExponents e s).Q - 1) / 2 - (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2) ∧
      ((pathExponents e s).Q - 1) / 2 - (pathExponents e s).Q * (max (1 - (pathExponents e s).P) 0 / 2) ≤ κ_max ∧
      B_min ≤ (1 - max (1 - (pathExponents e s).P) 0 / 2) * (pathCylinder e s.1).B ∧
      A_min ≤ (1 - max (1 - (pathExponents e s).P) 0 / 2) * (pathCylinder e s.1).A := by
    have h1 := hQ_cont.continuousAt.eventually (lt_mem_nhds hQ1)
    have h2 := hP_cont.continuousAt.eventually (gt_mem_nhds (by linarith : (pathExponents e s₀).P < P_max))
    have h3 := hκ_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hκ₀_pos))
    have h4 := hκ_cont.continuousAt.eventually (gt_mem_nhds (by linarith : κ₀ < κ_max))
    have h5 := ((continuous_const.sub hθ_cont).mul hB_cont).continuousAt.eventually (lt_mem_nhds hBmin_lt)
    have h6 := ((continuous_const.sub hθ_cont).mul hA_cont).continuousAt.eventually (lt_mem_nhds hAmin_lt)
    filter_upwards [h1, h2, h3, h4, h5, h6] with s hs1 hs2 hs3 hs4 hs5 hs6
    exact ⟨hs1, hs2.le, hs3.le, hs4.le, hs5.le, hs6.le⟩
  have hrev_lag : ∀ (s : Segment) (t y : ℝ),
      (pathCylinder e s.1).G (y - t) = MovingPlanes.sphericalLag l (pathCylinder e s.1).B (pathCylinder e s.1).A e₀ (t - y) := fun s t y => by
    change MovingPlanes.sphericalLag l (pathCylinder e s.1).A (pathCylinder e s.1).B e₀ (y - t) = _
    have := sphericalLag_rev l (pathCylinder e s.1).A (pathCylinder e s.1).B e₀ (t - y)
    simpa only [TailsAndChart.rev, neg_sub] using this
  have hdom₀ : ∀ t y, |L_fwd (s₀, x₀) y t| ≤ U_fn (s₀, x₀) t * Φ (t - y) := fun t y => by
    rw [hL_eq (s₀, x₀) hx₀ y t, hrev_lag s₀ t y]
    have hcb := fiber_comparison_bounds (pathExponents e s₀) hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
    have hcr := hcross_all s₀ x₀ hx₀
    have hcomm : x₀.1 y ^ (((pathExponents e s₀).P - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e s₀.1).B (pathCylinder e s₀.1).A e₀ (t - y) *
        x₀.2 t ^ (((pathExponents e s₀).Q - 1) / 2) =
        x₀.2 t ^ (((pathExponents e s₀).Q - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e s₀.1).B (pathCylinder e s₀.1).A e₀ (t - y) *
        x₀.1 y ^ (((pathExponents e s₀).P - 1) / 2) := by ring
    rw [hcomm]
    exact unif_majorant_pointwise hQ1 hP0_pos hPQ0 (by dsimp only [P_max]; linarith) hM_sup_ge1
      hc_low_pos hc_low_le1 hC₂_ge hκmin_pos (half_le_self hκ₀_pos.le)
      (by dsimp only [κ_max, κ₀, θ₀]; linarith) hBmin_lt.le hAmin_lt.le
      hx₀.2.2.1.pos hx₀.2.1.pos (fun t => (hsup_all s₀ x₀ hx₀ t).2) (fun s => (hsup_all s₀ x₀ hx₀ s).1)
      (fun t => (hcr t).1) (fun t y => by
        have hα : (pathExponents e s₀).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.1 t y) t y
  have hU₀_le : ∀ t, U_fn (s₀, x₀) t ≤ C_U := fun t =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx₀.2.2.1.pos t).le (hsup_all s₀ x₀ hx₀ t).2 hκmin_pos.le) hCunif_pos.le
  have hdom : ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
      (∀ t y, |L_fwd p y t| ≤ U_fn p t * Φ (t - y)) ∧ (∀ t, U_fn p t ≤ C_U) := by
    filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually hnbhd_s), self_mem_nhdsWithin]
      with p ⟨hQs1, hPs_le, hκs_ge, hκs_le, hBs_ge, hAs_ge⟩ hp_mem
    have hps : p.2 ∈ TailsAndChart.fiber (pathCylinder e p.1.1) := hp_mem
    have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
      rwa [cylOfExponents_pathExponents e p.1]
    have hcb := fiber_comparison_bounds (pathExponents e p.1) hx_cyl (hdec_all p.1 p.2 hx_cyl)
    have hcr := hcross_all p.1 p.2 hps
    refine ⟨fun t y => ?_, fun t => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hps.2.2.1.pos t).le (hsup_all p.1 p.2 hps t).2 hκmin_pos.le) hCunif_pos.le⟩
    rw [hL_eq p hps y t, hrev_lag p.1 t y]
    have hcomm : p.2.1 y ^ (((pathExponents e p.1).P - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e p.1.1).B (pathCylinder e p.1.1).A e₀ (t - y) *
        p.2.2 t ^ (((pathExponents e p.1).Q - 1) / 2) =
        p.2.2 t ^ (((pathExponents e p.1).Q - 1) / 2) *
        MovingPlanes.sphericalLag l (pathCylinder e p.1.1).B (pathCylinder e p.1.1).A e₀ (t - y) *
        p.2.1 y ^ (((pathExponents e p.1).P - 1) / 2) := by ring
    rw [hcomm]
    exact unif_majorant_pointwise hQs1 (Riesz.steinWeiss (pathExponents e p.1).admissible).P_pos
      (by rw [mul_comm]; exact (pathExponents e p.1).product) hPs_le hM_sup_ge1 hc_low_pos hc_low_le1 hC₂_ge
      hκmin_pos hκs_ge hκs_le hBs_ge hAs_ge
      hps.2.2.1.pos hps.2.1.pos (fun t => (hsup_all p.1 p.2 hps t).2) (fun s => (hsup_all p.1 p.2 hps s).1)
      (fun t => (hcr t).1) (fun t y => by
        have hα : (pathExponents e p.1).α = e.α := rfl
        simpa only [TailsAndChart.fields, pathCylinder, C₂, l, hα, pathExponents_A, pathExponents_B] using
          hcb.2.2.2.2.2.1 t y) t y
  have hvanish : ∀ δ > 0, ∃ M > 0,
      (∀ t, M < |t| → U_fn (s₀, x₀) t ≤ δ) ∧
      (∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ t, M < |t| → U_fn p t ≤ δ) := fun δ hδ =>
    c0_vanish_of_pow (fun p : Segment × TailsAndChart.Fields => p.2.2)
      (continuous_snd.comp continuous_snd) (fun _ hp => hp.2.2.1.pos) hx₀ hCunif_pos hκmin_pos hδ
  have hunif_adj : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀),
        ∀ q ∈ Compactness.sepRegion h H M, |L_fwd p q.2 q.1 - L_fwd (s₀, x₀) q.2 q.1| ≤ η := fun h H M hh0 hhH hM0 η hη => by
    have hH0 : 0 < H := hh0.trans hhH
    filter_upwards [hunif_fwd h H (M + H) hh0 hhH (by positivity) η hη] with p hp q hq
    have hq_swap : (q.2, q.1) ∈ Compactness.sepRegion h H (M + H) := by
      refine ⟨?_, ?_, ?_⟩
      · calc |q.2| = |q.1 - (q.1 - q.2)| := by ring_nf
          _ ≤ |q.1| + |q.1 - q.2| := abs_sub _ _
          _ ≤ M + H := add_le_add hq.1 hq.2.2
      · rw [abs_sub_comm]; exact hq.2.1
      · rw [abs_sub_comm]; exact hq.2.2
    exact hp (q.2, q.1) hq_swap
  have hadj_tend : Tendsto (fun p => (S_op p)†)
      (𝓝[Secant.familyGraph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))] (s₀, x₀))
      (𝓝 ((S_op (s₀, x₀))†)) :=
    Compactness.opNorm_tendsto_of_majorant_cuts hrep_adj (hrep_adj (s₀, x₀)) hLm_adj (hLm_adj (s₀, x₀))
      hΦ_nn hΦ_int hCU_pos hdom₀ hU₀_le hdom hvanish hunif_adj
  rw [Metric.tendsto_nhds] at hadj_tend ⊢
  intro ε hε
  filter_upwards [hadj_tend ε hε] with p hp
  rw [dist_eq_norm] at hp ⊢
  rwa [← map_sub, ContinuousLinearMap.adjoint.norm_map] at hp

def MatchesRadial {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData) : Prop :=
  ∀ (s : Segment) (x : TailsAndChart.Fields)
    (hx : x ∈ TailsAndChart.fiber (pathCylinder e s.1)),
    radial s x = radialOfFiber (pathExponents e s) ho
      (by rwa [cylOfExponents_pathExponents e s])
      (hdec_all s x (by rwa [cylOfExponents_pathExponents e s]))

theorem path_continuity_and_second {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields) (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1)) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields =>
        (pathExponents e p.1).P * (pathExponents e p.1).Q * (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s₀, x₀) ∧
    ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second)
      (Secant.familyGraph sol) (s₀, x₀) := by
  classical
  intro sol
  obtain ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, ⟨c_low, hc_low_pos, hc_low_le1, hcross_all⟩, _⟩ :=
    path_uniform_sup_and_energy e hdec_all
  have hx₀_cyl : x₀ ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s₀)) := by
    rwa [cylOfExponents_pathExponents e s₀]
  let S₀ := logConjOfFiber (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  let S_op : Segment × TailsAndChart.Fields → (Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) :=
    fun p =>
      if hp : p.2 ∈ sol p.1 then
        have hx_cyl : p.2 ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e p.1)) := by
          rwa [cylOfExponents_pathExponents e p.1]
        logConjOfFiber (pathExponents e p.1) ho hx_cyl (hdec_all p.1 p.2 hx_cyl)
      else S₀
  have hx₀' : x₀ ∈ sol s₀ := hx₀
  have hS_op_0 : S_op (s₀, x₀) = S₀ := by
    simp only [S_op, hx₀', ↓reduceDIte]; rfl
  have hS_lip : ∀ p ∈ Secant.familyGraph sol,
      |‖(radial p.1 p.2).T‖ - ‖(radial s₀ x₀).T‖| ≤ ‖S_op p - S₀‖ ∧
      |(radial p.1 p.2).nextNorm - (radial s₀ x₀).nextNorm| ≤ ‖S_op p - S₀‖ := fun p hp => by
    have hps : p.2 ∈ sol p.1 := hp
    rw [hrad_eq p.1 p.2 hps, hrad_eq s₀ x₀ hx₀]
    simp only [S_op, hps, ↓reduceDIte, S₀, logConjOfFiber]
    exact Compactness.abs_radialData_nextNorm_sub_le _ _ _ _ _ _
  let L_fwd : Segment × TailsAndChart.Fields → ℝ → ℝ → ℝ := fun p t y =>
    if _hp : p.2 ∈ sol p.1 then
      p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) *
        p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2)
    else
      x₀.1 t ^ (((pathExponents e s₀).P - 1) / 2) *
        (pathCylinder e s₀.1).G (t - y) *
        x₀.2 y ^ (((pathExponents e s₀).Q - 1) / 2)
  have hL_eq : ∀ p : Segment × TailsAndChart.Fields, p.2 ∈ sol p.1 →
      ∀ t y, L_fwd p t y = p.2.1 t ^ (((pathExponents e p.1).P - 1) / 2) *
        (pathCylinder e p.1.1).G (t - y) * p.2.2 y ^ (((pathExponents e p.1).Q - 1) / 2) := fun p hp t y => by
    simp only [L_fwd, hp, ↓reduceDIte]
  have hrep_fwd : ∀ p, Compactness.RepresentsGen (S_op p) (L_fwd p) := fun p => by
    dsimp only [S_op, L_fwd]
    split_ifs with hp
    · have hG : (pathCylinder e p.1.1).G = (cylOfExponents (pathExponents e p.1)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e p.1).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj (pathExponents e p.1) ho _ _
    · have hG : (pathCylinder e s₀.1).G = (cylOfExponents (pathExponents e s₀)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e s₀).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  have hrep_adj : ∀ p, Compactness.RepresentsGen ((S_op p)†) (fun t y => L_fwd p y t) := fun p => by
    dsimp only [S_op, L_fwd]
    split_ifs with hp
    · have hG : (pathCylinder e p.1.1).G = (cylOfExponents (pathExponents e p.1)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e p.1).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj_adj (pathExponents e p.1) ho _ _
    · have hG : (pathCylinder e s₀.1).G = (cylOfExponents (pathExponents e s₀)).G :=
        congrArg TailsAndChart.Cylinder.G (cylOfExponents_pathExponents e s₀).symm
      rw [hG]
      exact representsGen_radialOfFiber_logConj_adj (pathExponents e s₀) ho hx₀_cyl (hdec_all s₀ x₀ hx₀_cyl)
  have hLm_fwd : ∀ p, Measurable (Function.uncurry (L_fwd p)) := fun p => by
    dsimp only [Function.uncurry, L_fwd]
    split_ifs
    · exact (((p.2.1.continuous.measurable.pow_const _).comp measurable_fst).mul
        ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).mul
        ((p.2.2.continuous.measurable.pow_const _).comp measurable_snd)
    · exact (((x₀.1.continuous.measurable.pow_const _).comp measurable_fst).mul
        ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).mul
        ((x₀.2.continuous.measurable.pow_const _).comp measurable_snd)
  have hLm_adj : ∀ p, Measurable (Function.uncurry (fun t y => L_fwd p y t)) := fun p =>
    (hLm_fwd p).comp measurable_swap
  have hunif_fwd : ∀ h H M : ℝ, 0 < h → h < H → 0 < M → ∀ η > 0,
      ∀ᶠ p in 𝓝[Secant.familyGraph sol] (s₀, x₀), ∀ q ∈ Compactness.sepRegion h H M,
        |L_fwd p q.1 q.2 - L_fwd (s₀, x₀) q.1 q.2| ≤ η := fun h H M hh0 hhH hM0 η hη => by
    filter_upwards [path_L_fwd_unif_sepRegion e hM_sup_ge1 hsup_all s₀ x₀ hx₀ h H M hh0 hhH hM0 η hη,
      self_mem_nhdsWithin] with p hp hp_mem q hq
    have hps : p.2 ∈ sol p.1 := hp_mem
    simp only [L_fwd, hps, hx₀', ↓reduceDIte]
    exact hp q hq
  have hS_cont : Tendsto S_op (𝓝[Secant.familyGraph sol] (s₀, x₀)) (𝓝 S₀) := by
    rw [← hS_op_0]
    by_cases hP1 : 1 < (pathExponents e s₀).P
    · exact path_S_op_tendsto_P e hdec_all hM_sup_ge1 hc_low_pos hc_low_le1 hsup_all hcross_all
        S_op L_fwd hL_eq hrep_fwd hLm_fwd s₀ x₀ hx₀ hP1 hunif_fwd
    · push Not at hP1
      have hQ1 : 1 < (pathExponents e s₀).Q := by
        have hP0_pos : 0 < (pathExponents e s₀).P := (Riesz.steinWeiss (pathExponents e s₀).admissible).P_pos
        have hPQ0 := (pathExponents e s₀).product
        by_contra hQle; push Not at hQle
        have : (pathExponents e s₀).P * (pathExponents e s₀).Q ≤ 1 := by nlinarith
        linarith
      exact path_S_op_tendsto_Q e hdec_all hM_sup_ge1 hc_low_pos hc_low_le1 hsup_all hcross_all
        S_op L_fwd hL_eq hrep_adj hLm_adj s₀ x₀ hx₀ hQ1 hunif_fwd
  have hT_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => ‖(radial p.1 p.2).T‖)
      (Secant.familyGraph sol) (s₀, x₀) := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hS_cont ε hε, self_mem_nhdsWithin] with p hp hpmem
    rw [Real.dist_eq]
    exact (hS_lip p hpmem).1.trans_lt (by simpa only [dist_eq_norm] using hp)
  have hnext_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).nextNorm)
      (Secant.familyGraph sol) (s₀, x₀) := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hS_cont ε hε, self_mem_nhdsWithin] with p hp hpmem
    rw [Real.dist_eq]
    exact (hS_lip p hpmem).2.trans_lt (by simpa only [dist_eq_norm] using hp)
  have hsecond_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second)
      (Secant.familyGraph sol) (s₀, x₀) := by
    have heq : (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).second) =
        fun p => ‖(radial p.1 p.2).T‖ ^ 2 := by funext p; rfl
    rw [heq]; exact hT_cont.pow 2
  have hthird_cont : ContinuousWithinAt (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s₀, x₀) := by
    have heq : (fun p : Segment × TailsAndChart.Fields => (radial p.1 p.2).third) =
        fun p => (radial p.1 p.2).nextNorm ^ 2 := by funext p; rfl
    rw [heq]; exact hnext_cont.pow 2
  have hpq_cont : Continuous (fun s : Segment => (pathExponents e s).P * (pathExponents e s).Q) :=
    ((pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm).mul
      ((pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm)
  exact ⟨(hpq_cont.comp continuous_fst).continuousWithinAt.mul hthird_cont, hsecond_cont⟩

private lemma represents_lpMeasureCast {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (C : Riesz.L2 ν₁ →L[ℝ] Riesz.L2 μ₁) (K : ℝ → ℝ → ℝ)
    (hC : Riesz.Represents C K) :
    Riesz.Represents
      ((Compactness.isoCLM (Compactness.lpMeasureCast hμ)).comp
        (C.comp (Compactness.isoCLM (Compactness.lpMeasureCast hν).symm))) K := by
  subst hμ; subst hν
  have hEq : (Compactness.isoCLM (Compactness.lpMeasureCast (rfl : μ₁ = μ₁))).comp
      (C.comp (Compactness.isoCLM (Compactness.lpMeasureCast (rfl : ν₁ = ν₁)).symm)) = C := by
    ext g; rfl
  rwa [hEq]

private lemma lpMeasureCast_ae {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ = μ₂) (f : Riesz.L2 μ₁) :
    ((Compactness.lpMeasureCast hμ f : ℝ → ℝ) =ᵐ[μ₂] (f : ℝ → ℝ)) := by
  subst hμ; exact EventuallyEq.rfl

private lemma tailsMedian_eq_medianIntegral (f : ℝ → ℝ) :
    TailsAndChart.median f = MorseCompactness.medianIntegral f 0 := by
  simp [TailsAndChart.median, MorseCompactness.medianIntegral]

private lemma radialLaw_log_second_bound {n : ℕ} (E : Exponents n)
    (x : TailsAndChart.Fields) (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    (D : Global.RadialData)
    (hD : TailsAndChart.RadialLaw D (cylOfExponents E) (TailsAndChart.fields x))
    (hM_eq : hD.M = ∫ t, x.1 t ^ (E.P + 1)) :
    let S := ∫ t, x.1 t ^ (E.P + 1)
    let μ₀ := volume.withDensity fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))
    let ν₀ := volume.withDensity fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))
    ∃ (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀) (C : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀),
      Hardy.Law μ₀ ν₀ (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ∧
      Riesz.Represents C (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ∧
      ∀ g : Riesz.L2 μ₀, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ D.second * ‖g‖ ^ 2 := by
  intro S μ₀ ν₀
  obtain ⟨_, _, _, _, hint1, hint2, hS_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  have hx1_pos : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2_pos : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    dsimp only [μ₀]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint1.const_mul S⁻¹)
        (ae_of_all _ fun t => mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx1_pos t) _).le),
      integral_const_mul, inv_mul_cancel₀ hS_pos.ne', ENNReal.ofReal_one]
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    refine ⟨?_⟩
    dsimp only [ν₀]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint2.const_mul S⁻¹)
        (ae_of_all _ fun t => mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx2_pos t) _).le),
      integral_const_mul, ← hE_eq, inv_mul_cancel₀ hS_pos.ne', ENNReal.ofReal_one]
  have hμ_eq : D.μ = Measure.map Real.exp μ₀ := by
    rw [hD.left, hM_eq]
    unfold TailsAndChart.firstMarginal
    congr 2; ext1 t; simp only [cylOfExponents, TailsAndChart.power, TailsAndChart.fields, S, div_eq_inv_mul]
  have hν_eq : D.ν = Measure.map Real.exp ν₀ := by
    rw [hD.right, hM_eq]
    unfold TailsAndChart.firstMarginal
    congr 2; ext1 y; simp only [cylOfExponents, TailsAndChart.power, TailsAndChart.fields, S, div_eq_inv_mul]
  let eμ : Riesz.L2 D.μ ≃ₗᵢ[ℝ] Riesz.L2 μ₀ :=
    (Compactness.lpMeasureCast hμ_eq).trans (expPullEquiv μ₀)
  let eν : Riesz.L2 D.ν ≃ₗᵢ[ℝ] Riesz.L2 ν₀ :=
    (Compactness.lpMeasureCast hν_eq).trans (expPullEquiv ν₀)
  let C_log : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀ :=
    (Compactness.isoCLM eμ).comp (D.C.comp (Compactness.isoCLM eν.symm))
  have hlaw_log : Hardy.Law μ₀ ν₀ (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := by
    have heq1 : ∀ t, x.1 t = ∫ y, (cylOfExponents E).G (t - y) * x.2 y ^ E.Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv, TailsAndChart.fields] at h
      change x.1 t = ∫ z, (cylOfExponents E).G z * x.2 (t - z) ^ E.Q at h
      rw [h, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * x.2 (t - z) ^ E.Q) volume t]
      simp_rw [sub_sub_cancel]
    have heq2 : ∀ y, x.2 y = ∫ t, (cylOfExponents E).G (t - y) * x.1 t ^ E.P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (cylOfExponents E).G z * x.1 (y + z) ^ E.P at h
      rw [h, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * x.1 (y + z) ^ E.P) y]
      simp_rw [add_sub_cancel]
    have hw₁_m : Measurable (fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))) :=
      (measurable_const.mul (x.1.continuous.measurable.pow_const _)).ennreal_ofReal
    have hw₂_m : Measurable (fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))) :=
      (measurable_const.mul (x.2.continuous.measurable.pow_const _)).ennreal_ofReal
    have hrow : ∀ t : ℝ, Hardy.Marginal ν₀ (fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := fun t => by
      have hrow_int : Integrable (fun y => (cylOfExponents E).G (t - y) * x.2 y ^ E.Q) volume :=
        Integrable.of_integral_ne_zero ((heq1 t).symm.trans_ne (hx1_pos t).ne')
      have hrew : (fun y => (ENNReal.ofReal (S⁻¹ * x.2 y ^ (E.Q + 1))).toReal •
          (S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y))) =
          fun y => (x.1 t)⁻¹ * ((cylOfExponents E).G (t - y) * x.2 y ^ E.Q) := by
        ext y
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx2_pos y) _).le),
          Real.rpow_add_one (hx2_pos y).ne']
        field_simp [hS_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']; ring
      have hint_ν₀ : Integrable (fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) ν₀ :=
        (integrable_withDensity_iff_integrable_smul₀' hw₂_m.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (by rw [hrew]; exact hrow_int.const_mul _)
      refine ⟨hint_ν₀, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hw₂_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        hrew, integral_const_mul, ← heq1 t, inv_mul_cancel₀ (hx1_pos t).ne']
    have hcol : ∀ y : ℝ, Hardy.Marginal μ₀ (fun t => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := fun y => by
      have hcol_int : Integrable (fun t => (cylOfExponents E).G (t - y) * x.1 t ^ E.P) volume :=
        Integrable.of_integral_ne_zero ((heq2 y).symm.trans_ne (hx2_pos y).ne')
      have hrew : (fun t => (ENNReal.ofReal (S⁻¹ * x.1 t ^ (E.P + 1))).toReal •
          (S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y))) =
          fun t => (x.2 y)⁻¹ * ((cylOfExponents E).G (t - y) * x.1 t ^ E.P) := by
        ext t
        rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_pos.mpr hS_pos).le (Real.rpow_pos_of_pos (hx1_pos t) _).le),
          Real.rpow_add_one (hx1_pos t).ne']
        field_simp [hS_pos.ne', (hx1_pos t).ne', (hx2_pos y).ne']; ring
      have hint_μ₀ : Integrable (fun t => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) μ₀ :=
        (integrable_withDensity_iff_integrable_smul₀' hw₁_m.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr (by rw [hrew]; exact hcol_int.const_mul _)
      refine ⟨hint_μ₀, ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul hw₁_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        hrew, integral_const_mul, ← heq2 y, inv_mul_cancel₀ (hx2_pos y).ne']
    have hjoint : Integrable (Function.uncurry fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) (μ₀.prod ν₀) := by
      have hmK : Measurable (Function.uncurry fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) :=
        (measurable_const.mul ((measurable_sphericalLag _ _ _ _).comp (measurable_fst.sub measurable_snd))).div
          ((x.1.continuous.measurable.comp measurable_fst).mul (x.2.continuous.measurable.comp measurable_snd))
      rw [integrable_prod_iff hmK.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun t => (hrow t).1, (integrable_const (1 : ℝ)).congr (ae_of_all _ fun t => ?_)⟩
      dsimp only [Function.uncurry]
      have hnn : ∀ y, ‖S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)‖ =
          S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) := fun y =>
        Real.norm_of_nonneg (div_nonneg (mul_nonneg hS_pos.le (MovingPlanes.sphericalLag_nonneg _ _ _ _ _))
          (mul_pos (hx1_pos t) (hx2_pos y)).le)
      simp_rw [hnn]
      exact (hrow t).2.symm
    exact ⟨hjoint, ae_of_all _ hrow, ae_of_all _ hcol⟩
  have hrep_log : Riesz.Represents C_log (fun t y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y)) := by
    have hC_cast := represents_lpMeasureCast hμ_eq hν_eq D.C D.K D.reprC
    have hpull := representsGen_expPull_conj D.measurable hC_cast
    have hClog_eq : C_log = (Compactness.isoCLM (expPullEquiv μ₀)).comp
        (((Compactness.isoCLM (Compactness.lpMeasureCast hμ_eq)).comp
          (D.C.comp (Compactness.isoCLM (Compactness.lpMeasureCast hν_eq).symm))).comp
          (Compactness.isoCLM (expPullEquiv ν₀).symm)) := by
      ext g; rfl
    rw [hClog_eq]
    intro g
    filter_upwards [hpull g] with t ⟨hint, heq⟩
    have hν₀_ne : ∀ᵐ y ∂ν₀, y ≠ t := withDensity_absolutelyContinuous _ _ (volume.ae_ne t)
    have hker_ae : (fun y => D.K (Real.exp t) (Real.exp y) * g y) =ᵐ[ν₀]
        fun y => S * (cylOfExponents E).G (t - y) / (x.1 t * x.2 y) * g y := by
      filter_upwards [hν₀_ne] with y hyt
      congr 1
      rw [hD.kernel t y (ne_comm.mp hyt), hM_eq]
      dsimp only [TailsAndChart.fields, S]
    exact ⟨hint.congr hker_ae, heq.trans (integral_congr_ae hker_ae)⟩
  refine ⟨hμ₀_prob, hν₀_prob, C_log, hlaw_log, hrep_log, fun g hg_cen => ?_⟩
  have hadj : (C_log†) g = eν ((D.C†) (eμ.symm g)) := by
    dsimp only [C_log]
    rw [Compactness.adjoint_iso_conj eμ eν D.C]
    rfl
  rw [hadj, eν.norm_map]
  have hcen_rad : Riesz.Centered (eμ.symm g) := by
    unfold Riesz.Centered
    have hcomp_ae : (fun t : ℝ => (eμ.symm g : ℝ → ℝ) (Real.exp t)) =ᵐ[μ₀] g := by
      have h1 := expPullEquiv_ae μ₀ ((Compactness.lpMeasureCast hμ_eq) (eμ.symm g))
      have h2 : (Compactness.lpMeasureCast hμ_eq) (eμ.symm g) = (expPullEquiv μ₀).symm g := by
        change (Compactness.lpMeasureCast hμ_eq) ((Compactness.lpMeasureCast hμ_eq).symm ((expPullEquiv μ₀).symm g)) = _
        exact LinearIsometryEquiv.apply_symm_apply _ _
      rw [h2, LinearIsometryEquiv.apply_symm_apply] at h1
      have hcast_eq : ((Compactness.lpMeasureCast hμ_eq) (eμ.symm g) : ℝ → ℝ) =ᵐ[Measure.map Real.exp μ₀]
          (eμ.symm g : ℝ → ℝ) := lpMeasureCast_ae hμ_eq (eμ.symm g)
      rw [h2] at hcast_eq
      have hmp : MeasurePreserving Real.exp μ₀ (Measure.map Real.exp μ₀) := ⟨Real.measurable_exp, rfl⟩
      filter_upwards [h1, hmp.quasiMeasurePreserving.ae hcast_eq] with t ht1 ht2
      exact ht2.symm.trans ht1.symm
    have hint_rad : (∫ r, (eμ.symm g : ℝ → ℝ) r ∂D.μ) = ∫ t, g t ∂μ₀ := by
      have hmeas_g : AEStronglyMeasurable (eμ.symm g : ℝ → ℝ) (Measure.map Real.exp μ₀) := by
        rw [← hμ_eq]; exact Lp.aestronglyMeasurable _
      have hEq_int : (∫ r, (eμ.symm g : ℝ → ℝ) r ∂D.μ) = ∫ r, (eμ.symm g : ℝ → ℝ) r ∂Measure.map Real.exp μ₀ :=
        congrArg (fun ν => ∫ r, (eμ.symm g : ℝ → ℝ) r ∂ν) hμ_eq
      rw [hEq_int, integral_map Real.measurable_exp.aemeasurable hmeas_g, integral_congr_ae hcomp_ae]
    rw [hint_rad]
    exact hg_cen
  have := D.probμ; have := D.probν; have := D.atomμ; have := D.atomν
  have htr := Riesz.transfer_norm D.law D.reprC hcen_rad
  have hDnorm : ‖Riesz.Dop D.μ (eμ.symm g)‖ = ‖eμ.symm g‖ := by
    have hn := (Riesz.lift_centered (Riesz.Dop D.μ (eμ.symm g))).2
    rw [Riesz.Dop_inverse hcen_rad] at hn
    exact hn.symm
  have hle : ‖(D.C†) (eμ.symm g)‖ ≤ ‖D.T‖ * ‖g‖ := by
    rw [← htr]
    calc ‖(D.T†) (Riesz.Dop D.μ (eμ.symm g))‖
        ≤ ‖D.T†‖ * ‖Riesz.Dop D.μ (eμ.symm g)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖D.T‖ * ‖g‖ := by rw [ContinuousLinearMap.adjoint.norm_map, hDnorm, eμ.symm.norm_map]
  unfold Global.RadialData.second
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma path_radial_log_second_bound {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (s : Segment) (x : TailsAndChart.Fields) (hx : x ∈ TailsAndChart.fiber (pathCylinder e s.1))
    (hdec : StrictAntiOn (SecantSpectrum.unroll ((pathExponents e s).a - (pathExponents e s).β) x.1) (Ioi 0) ∧
            StrictAntiOn (SecantSpectrum.unroll ((pathExponents e s).b - (pathExponents e s).γ) x.2) (Ioi 0))
    (D : Global.RadialData)
    (hD : D = radialOfFiber (pathExponents e s) ho (by rwa [cylOfExponents_pathExponents e s]) hdec) :
    let S := ∫ t, x.1 t ^ ((pathExponents e s).P + 1)
    let μ₀ := volume.withDensity fun t => ENNReal.ofReal (S⁻¹ * x.1 t ^ ((pathExponents e s).P + 1))
    let ν₀ := volume.withDensity fun y => ENNReal.ofReal (S⁻¹ * x.2 y ^ ((pathExponents e s).Q + 1))
    ∃ (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure ν₀) (C : Riesz.L2 ν₀ →L[ℝ] Riesz.L2 μ₀),
      Hardy.Law μ₀ ν₀ (fun t y => S * (pathCylinder e s.1).G (t - y) / (x.1 t * x.2 y)) ∧
      Riesz.Represents C (fun t y => S * (pathCylinder e s.1).G (t - y) / (x.1 t * x.2 y)) ∧
      ∀ g : Riesz.L2 μ₀, Riesz.Centered g → ‖(C†) g‖ ^ 2 ≤ D.second * ‖g‖ ^ 2 := by
  intro S μ₀ ν₀
  subst hD
  have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
    rwa [cylOfExponents_pathExponents e s]
  simpa only [cylOfExponents_pathExponents e s] using
    radialLaw_log_second_bound (pathExponents e s) x hx_cyl
      (radialOfFiber (pathExponents e s) ho hx_cyl hdec)
      (radialLaw_of_fiber (pathExponents e s) ho hx_cyl hdec) rfl

private lemma fiber_pathCylinder_iff {n : ℕ} (e : Exponents n) {M_sup : ℝ}
    (hsup_all : ∀ (s : Segment) (x : TailsAndChart.Fields),
      x ∈ TailsAndChart.fiber (pathCylinder e s.1) → ∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup)
    (s : Segment) (x : C₀(ℝ, ℝ) × C₀(ℝ, ℝ)) :
    x ∈ TailsAndChart.fiber (pathCylinder e s.1) ↔
      (∀ t, 0 < x.1 t ∧ 0 < x.2 t) ∧
      (∀ t, x.1 t ≤ M_sup ∧ x.2 t ≤ M_sup) ∧
      (∀ t, Integrable (fun y => (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) volume ∧
        x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) ∧
      (∀ y, Integrable (fun t => (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) volume ∧
        x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) ∧
      Integrable (fun t => x.1 t ^ ((pathExponents e s).P + 1)) volume ∧
      Integrable (fun y => x.2 y ^ ((pathExponents e s).Q + 1)) volume ∧
      (∫ t, x.1 t ^ ((pathExponents e s).P + 1)) = (∫ y, x.2 y ^ ((pathExponents e s).Q + 1)) ∧
      MorseCompactness.medianIntegral (fun t => x.1 t ^ ((pathExponents e s).P + 1)) 0 = 0 := by
  constructor
  · intro hx
    have hx_cyl : x ∈ TailsAndChart.fiber (cylOfExponents (pathExponents e s)) := by
      rwa [cylOfExponents_pathExponents e s]
    obtain ⟨_, _, _, _, hint1, hint2, _, hE_eq⟩ := fiber_regular_and_energy (pathExponents e s) hx_cyl
    have hconv1 : ∀ t, Integrable (fun y => (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q) volume ∧
        x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := fun t => by
      have h := congrFun (congrArg Prod.fst hx.1.1) t
      simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields] at h
      change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1 at h
      rw [← pathExponents_Q e s] at h
      have heqt : x.1 t = ∫ y, (pathCylinder e s.1).G (t - y) * x.2 y ^ (pathExponents e s).Q := by
        rw [h, ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
        simp_rw [sub_sub_cancel]
      exact ⟨Integrable.of_integral_ne_zero (heqt.symm.trans_ne (hx.2.1.pos t).ne'), heqt⟩
    have hconv2 : ∀ y, Integrable (fun t => (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P) volume ∧
        x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := fun y => by
      have h := congrFun (congrArg Prod.snd hx.1.1) y
      simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields] at h
      change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1 at h
      rw [← pathExponents_P e s] at h
      have heqy : x.2 y = ∫ t, (pathCylinder e s.1).G (t - y) * x.1 t ^ (pathExponents e s).P := by
        rw [h, ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
        simp_rw [add_sub_cancel]
      exact ⟨Integrable.of_integral_ne_zero (heqy.symm.trans_ne (hx.2.2.1.pos y).ne'), heqy⟩
    have hmed : MorseCompactness.medianIntegral (fun t => x.1 t ^ ((pathExponents e s).P + 1)) 0 = 0 := by
      have hm := hx.1.2
      have hm' : TailsAndChart.median (fun t => x.1 t ^ ((pathExponents e s).P + 1)) = 0 := by
        change TailsAndChart.median (fun t => x.1 t ^ (pathP e s.1 + 1)) = 0 at hm
        rwa [← pathExponents_P e s] at hm
      rwa [tailsMedian_eq_medianIntegral] at hm'
    exact ⟨fun t => ⟨hx.2.1.pos t, hx.2.2.1.pos t⟩, hsup_all s x hx, hconv1, hconv2,
      hint1, hint2, hE_eq, hmed⟩
  · rintro ⟨hpos, hbdd, hconv1, hconv2, _, _, _, hmed⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext (funext fun t => ?_) (funext fun y => ?_)
      · simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv, TailsAndChart.fields]
        change x.1 t = ∫ z, (pathCylinder e s.1).G z * x.2 (t - z) ^ pathQ e s.1
        rw [← pathExponents_Q e s, (hconv1 t).2,
          ← integral_sub_left_eq_self (fun z => (pathCylinder e s.1).G z * x.2 (t - z) ^ (pathExponents e s).Q) volume t]
        simp_rw [sub_sub_cancel]
      · simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields]
        change x.2 y = ∫ z, (pathCylinder e s.1).G z * x.1 (y + z) ^ pathP e s.1
        rw [← pathExponents_P e s, (hconv2 y).2,
          ← integral_sub_right_eq_self (fun z => (pathCylinder e s.1).G z * x.1 (y + z) ^ (pathExponents e s).P) y]
        simp_rw [add_sub_cancel]
    · change TailsAndChart.median (fun t => x.1 t ^ (pathP e s.1 + 1)) = 0
      rw [← pathExponents_P e s, tailsMedian_eq_medianIntegral]
      exact hmed
    · exact ⟨fun t => (hpos t).1, x.1.continuous, ⟨M_sup, fun t => (hbdd t).1⟩,
        x.1.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    · exact ⟨fun t => (hpos t).2, x.2.continuous, ⟨M_sup, fun t => (hbdd t).2⟩,
        x.2.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    · exact x.1.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
    · exact x.2.zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

private theorem second_on_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (f : X → Y → ℝ) (s : ℕ → X) (x : ℕ → Y) (a : X) (b : Y)
    (h : ∀ j, x j ∈ F (s j)) (u : Tendsto s atTop (𝓝 a)) (v : Tendsto x atTop (𝓝 b))
    (e : ContinuousWithinAt (fun p : X × Y => f p.1 p.2) (Secant.familyGraph F) (a,b)) :
    Tendsto (fun j => f (s j) (x j)) atTop (𝓝 (f a b)) := by
  have w : Tendsto (fun j => (s j,x j)) atTop (𝓝[Secant.familyGraph F] (a,b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨u.prodMk_nhds v,Eventually.of_forall h⟩
  exact e.tendsto.comp w

private lemma path_second_seq_tendsto {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial)
    (sn : ℕ → Segment) (xn : ℕ → TailsAndChart.Fields)
    (s₀ : Segment) (x₀ : TailsAndChart.Fields)
    (hxn : ∀ k, xn k ∈ TailsAndChart.fiber (pathCylinder e (sn k).1))
    (hx₀ : x₀ ∈ TailsAndChart.fiber (pathCylinder e s₀.1))
    (hsn : Tendsto sn atTop (𝓝 s₀)) (hxn_tend : Tendsto xn atTop (𝓝 x₀)) :
    Tendsto (fun k => (radial (sn k) (xn k)).second) atTop (𝓝 (radial s₀ x₀).second) := by
  exact second_on_graph (fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1))
    (fun s x => (radial s x).second) sn xn s₀ x₀ hxn hsn hxn_tend
    (path_continuity_and_second e ho hdec_all radial hrad_eq s₀ x₀ hx₀).2

theorem path_compact_of_decreasing {n : ℕ} (e : Exponents n) (ho : e.α ≤ 2)
    (hdec_all : ∀ s : Segment, FiberDecreasing (pathExponents e s))
    (radial : Segment → TailsAndChart.Fields → Global.RadialData)
    (hrad_eq : MatchesRadial e ho hdec_all radial) :
    let sol := fun s : Segment => TailsAndChart.fiber (pathCylinder e s.1)
    IsCompact (Secant.familyGraph (fun s =>
      {x ∈ sol s | ((pathExponents e s).P * (pathExponents e s).Q) * (radial s x).second = 1})) := by
  intro sol
  have hn : 1 ≤ n := by exact_mod_cast e.admissible.dim
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hl : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
  have hln : (n : ℝ) - e.α < n := sub_lt_self _ e.admissible.order
  have hP_cont : Continuous (fun s : Segment => (pathExponents e s).P) :=
    (pathCylinder_continuous_params e).2.2.1.congr fun s => (pathExponents_P e s).symm
  have hQ_cont : Continuous (fun s : Segment => (pathExponents e s).Q) :=
    (pathCylinder_continuous_params e).2.2.2.congr fun s => (pathExponents_Q e s).symm
  obtain ⟨hG_pos, hG_cont, hG_mod, ⟨J₂, hJ₂⟩, _⟩ := path_kernel_props e
  obtain ⟨⟨M_sup, hM_sup_ge1, hsup_all⟩, _, ⟨c_en, hc_en_pos, hen_all⟩⟩ :=
    path_uniform_sup_and_energy e hdec_all
  refine MorseCompactness.morse_one_familyGraph_isCompact
    (fun s => (pathExponents e s).P) (fun s => (pathExponents e s).Q)
    (fun s => (pathCylinder e s.1).G) sol radial
    hP_cont hQ_cont
    (fun s => (Riesz.steinWeiss (pathExponents e s).admissible).P_pos)
    (fun s => (Riesz.steinWeiss (pathExponents e s).admissible).Q_pos)
    (fun s => (pathExponents e s).product)
    (fun s => measurable_sphericalLag _ _ _ _)
    hG_pos
    (fun s w => MovingPlanes.sphericalLag_nonneg _ _ _ _ w)
    (fun s => TailsAndChart.spherical_subcritical he hl hln (pathA_pos e s.2) (pathB_pos e s.2))
    hG_cont hG_mod J₂ hJ₂ M_sup hM_sup_ge1
    (fiber_pathCylinder_iff e hsup_all)
    c_en hc_en_pos hen_all
    (fun s x hx =>
      path_radial_log_second_bound e ho s x hx
        (hdec_all s x (by rwa [cylOfExponents_pathExponents e s]))
        (radial s x) (hrad_eq s x hx))
    (path_second_seq_tendsto e ho hdec_all radial hrad_eq)

end ContinuityAndCompactness

end Tier2

/-! ## Euler normalization and orbit transport, adapted from Phase 2C. -/

lemma support_pos_of_unit_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hunit : (∫ x, |f x| ^ p) = 1) :
    0 < volume (Function.support f) := by
  by_contra h
  have hzero : volume (Function.support f) = 0 := le_antisymm (not_lt.mp h) bot_le
  have hae : f =ᵐ[volume] 0 := by
    rw [EventuallyEq, ae_iff]
    exact hzero
  have hint : (∫ x, |f x| ^ p) = 0 := by
    have hae' : (fun x => |f x| ^ p) =ᵐ[volume] fun _ => (0 : ℝ) :=
      hae.mono fun x hx => by simp [hx, Real.zero_rpow hp.ne']
    rw [integral_congr_ae hae', integral_zero]
  linarith

theorem extremal_pairing_eq_sharpConst {n : ℕ} (e : Exponents n) {f : Pair n}
    (hext : e.extremal f) :
    e.pairing f = LiebExistence.sharpConst e ∧ 0 < e.pairing f := by
  have hle : |e.pairing f| ≤ LiebExistence.sharpConst e :=
    LiebExistence.abs_pairing_le_sharpConst_unit e hext.1
  obtain ⟨g, hg_ext, hg_pair, _, _, _⟩ := LiebExistence.exists_extremal e
  have hge : LiebExistence.sharpConst e ≤ |e.pairing f| := by
    have h1 := hext.2.2 g hg_ext.1
    rwa [hg_pair, abs_of_pos (LiebExistence.sharpConst_pos e)] at h1
  have habs : |e.pairing f| = LiebExistence.sharpConst e := le_antisymm hle hge
  have hnn : 0 ≤ e.pairing f := by
    unfold Exponents.pairing Exponents.potential
    refine integral_nonneg_of_ae ?_
    filter_upwards [hext.2.1] with x hx
    refine mul_nonneg hx.1 (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_)
    refine integral_nonneg_of_ae ?_
    filter_upwards [hext.2.1] with y hy
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hy.2
  rw [abs_of_nonneg hnn] at habs
  exact ⟨habs, habs.symm ▸ LiebExistence.sharpConst_pos e⟩

theorem extremal_to_solves_unconditional {n : ℕ} (e : Exponents n) {f : Pair n}
    (hext : e.extremal f) :
    let C := e.pairing f
    let E := C ^ (-(n : ℝ) / (e.α - e.β - e.γ))
    let U : Space n → ℝ := fun x => E ^ (1 / (e.P + 1)) * f.1 x ^ (e.p - 1)
    let V : Space n → ℝ := fun y => E ^ (1 / (e.Q + 1)) * f.2 y ^ (e.r - 1)
    e.solves (U, V) ∧ (∫ x, U x ^ (e.P + 1)) = E ∧ (∫ y, V y ^ (e.Q + 1)) = E := by
  have hC_pos : 0 < e.pairing f := (extremal_pairing_eq_sharpConst e hext).2
  obtain ⟨_, _, hsw⟩ := e.steinWeiss
  obtain ⟨_, _, hsw_swap⟩ := e.steinWeiss_swap
  have hS_mem := (hsw hext.1.2.1).2.1
  have hSt_mem := (hsw_swap hext.1.1).2.1
  have hsupp2 : 0 < volume (Function.support f.2) :=
    support_pos_of_unit_rpow (LiebExistence.r_pos e) hext.1.2.2.2
  have hsupp1 : 0 < volume (Function.support f.1) :=
    support_pos_of_unit_rpow (LiebExistence.p_pos e) hext.1.2.2.1
  have hS_pos : ∀ᵐ x, 0 < e.potential e.β e.γ f.2 x :=
    e.potential_pos hext.1.2.1 (hext.2.1.mono fun _ h => h.2) hsupp2
  have hSt_pos : ∀ᵐ y, 0 < e.potential e.γ e.β f.1 y := by
    have h := (LiebExistence.swapExp e).potential_pos hext.1.1 (hext.2.1.mono fun _ h => h.1) hsupp1
    simpa only [LiebExistence.swapExp, Exponents.potential] using h
  exact MorseCompactness.extremal_to_solves e hext hC_pos hS_mem hSt_mem hS_pos hSt_pos
    (fun g hg => LiebExistence.pairing_adjoint e hext.1.1 hg)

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

def shiftC0 (h : ℝ) (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) where
  toFun := fun t => f (t + h)
  continuous_toFun := f.continuous.comp (continuous_id.add continuous_const)
  zero_at_infty' := by
    have ht : Tendsto (fun t : ℝ => t + h) (cocompact ℝ) (cocompact ℝ) := by
      rw [cocompact_eq_atBot_atTop]
      exact Filter.tendsto_sup.mpr
        ⟨(tendsto_atBot_add_const_right atBot h tendsto_id).mono_right le_sup_left,
         (tendsto_atTop_add_const_right atTop h tendsto_id).mono_right le_sup_right⟩
    exact f.zero_at_infty'.comp ht

lemma shiftC0_apply (h : ℝ) (f : C₀(ℝ, ℝ)) (t : ℝ) : shiftC0 h f t = f (t + h) := rfl

lemma exists_shift_mem_fiber {n : ℕ} (E : Exponents n) {u₀ v₀ : C₀(ℝ, ℝ)}
    (hu_pos : ∀ t, 0 < u₀ t) (hv_pos : ∀ t, 0 < v₀ t)
    (heq1 : ∀ t, u₀ t = ∫ z, (cylOfExponents E).G z * v₀ (t - z) ^ E.Q)
    (heq2 : ∀ y, v₀ y = ∫ z, (cylOfExponents E).G z * u₀ (y + z) ^ E.P)
    (hint1 : Integrable (fun t => u₀ t ^ (E.P + 1)) volume) :
    ∃ h : ℝ, (shiftC0 h u₀, shiftC0 h v₀) ∈ TailsAndChart.fiber (cylOfExponents E) := by
  obtain ⟨h, hh_med, _⟩ := MorseCompactness.existsUnique_shift_median_zero (P := E.P)
    (ae_of_all _ hu_pos) hint1
  refine ⟨h, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext (funext fun t => ?_) (funext fun y => ?_)
    · simp only [TailsAndChart.T, zero_mul, Real.exp_zero, one_mul, TailsAndChart.conv,
        TailsAndChart.fields, shiftC0_apply]
      have := heq1 (t + h)
      simpa only [cylOfExponents, add_sub_right_comm] using this
    · simp only [TailsAndChart.T, TailsAndChart.convRev, TailsAndChart.fields, shiftC0_apply]
      have := heq2 (y + h)
      simpa only [cylOfExponents, add_right_comm] using this
  · change TailsAndChart.median (fun t => u₀ (t + h) ^ (E.P + 1)) = 0
    rw [tailsMedian_eq_medianIntegral]
    exact hh_med
  · obtain ⟨C₁, hC₁⟩ := u₀.toBCF.isBounded_range.subset_closedBall 0
    refine ⟨fun t => hu_pos (t + h), (shiftC0 h u₀).continuous, ⟨C₁, fun t => ?_⟩,
      (shiftC0 h u₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    have hmem := hC₁ ⟨t + h, rfl⟩
    simpa [TailsAndChart.fields, shiftC0_apply, Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (hu_pos (t + h)).le] using hmem
  · obtain ⟨C₂, hC₂⟩ := v₀.toBCF.isBounded_range.subset_closedBall 0
    refine ⟨fun t => hv_pos (t + h), (shiftC0 h v₀).continuous, ⟨C₂, fun t => ?_⟩,
      (shiftC0 h v₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)⟩
    have hmem := hC₂ ⟨t + h, rfl⟩
    simpa [TailsAndChart.fields, shiftC0_apply, Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (hv_pos (t + h)).le] using hmem
  · exact (shiftC0 h u₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)
  · exact (shiftC0 h v₀).zero_at_infty'.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

lemma physicalPairOfFields_shift {n : ℕ} (E : Exponents n) (h : ℝ) (u₀ v₀ : C₀(ℝ, ℝ)) :
    (∀ y : Space n, y ≠ 0 →
      (physicalPairOfFields E (shiftC0 h u₀, shiftC0 h v₀)).1 y =
        Real.exp h ^ E.a * (physicalPairOfFields E (u₀, v₀)).1 (Real.exp h • y)) ∧
    (∀ y : Space n, y ≠ 0 →
      (physicalPairOfFields E (shiftC0 h u₀, shiftC0 h v₀)).2 y =
        Real.exp h ^ E.b * (physicalPairOfFields E (u₀, v₀)).2 (Real.exp h • y)) := by
  have hexp_pos : 0 < Real.exp h := Real.exp_pos h
  have haux : ∀ (a β : ℝ) (f : C₀(ℝ, ℝ)) (y : Space n), y ≠ 0 →
      Secant.physical β (SecantSpectrum.unroll (a - β) (shiftC0 h f)) ‖y‖ =
        Real.exp h ^ a * Secant.physical β (SecantSpectrum.unroll (a - β) f) ‖Real.exp h • y‖ := fun a β f y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 : ∀ (g : C₀(ℝ, ℝ)) (r : ℝ), 0 < r →
        Secant.physical β (SecantSpectrum.unroll (a - β) g) r = r ^ (-a) * g (Real.log r) := fun g r hr => by
      simp only [Secant.physical, Secant.factor, SecantSpectrum.unroll]
      rw [← mul_assoc, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr, ← Real.exp_add]
      congr 2; ring
    have hnorm : ‖Real.exp h • y‖ = Real.exp h * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hexp_pos.le]
    rw [h1 (shiftC0 h f) ‖y‖ hny, hnorm, h1 f (Real.exp h * ‖y‖) (mul_pos hexp_pos hny),
      shiftC0_apply, Real.log_mul hexp_pos.ne' hny.ne', Real.log_exp, add_comm h (Real.log ‖y‖),
      Real.mul_rpow hexp_pos.le hny.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hexp_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
  exact ⟨fun y hy => haux E.a E.β u₀ y hy, fun y hy => haux E.b E.γ v₀ y hy⟩

private lemma physicalPairOfFields_nonneg {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) (y : Space n) :
    0 ≤ (physicalPairOfFields E x).1 y ∧ 0 ≤ (physicalPairOfFields E x).2 y := by
  refine ⟨?_, ?_⟩
  · unfold physicalPairOfFields Secant.physical Secant.factor SecantSpectrum.unroll
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.exp_pos _).le (hx.2.1.pos _).le)
  · unfold physicalPairOfFields Secant.physical Secant.factor SecantSpectrum.unroll
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.exp_pos _).le (hx.2.2.1.pos _).le)

theorem optimizerOfFields_props {n : ℕ} (E : Exponents n) {x : TailsAndChart.Fields}
    (hx : x ∈ TailsAndChart.fiber (cylOfExponents E)) :
    let U := (physicalPairOfFields E x).1
    let V := (physicalPairOfFields E x).2
    let E_tot := ∫ z : Space n, U z ^ (E.P + 1)
    let f := optimizerOfFields E x
    E_tot = (volume : Measure (Space n)).toSphere.real univ * ∫ t, x.1 t ^ (E.P + 1) ∧
    0 < E_tot ∧
    (∫ z : Space n, V z ^ (E.Q + 1)) = E_tot ∧
    E.unitPair f ∧
    (∀ z, 0 ≤ f.1 z ∧ 0 ≤ f.2 z) ∧
    E.pairing f = E_tot ^ (1 - 1 / E.p - 1 / E.r) ∧
    0 < E.pairing f ∧
    E.potential E.β E.γ f.2 =ᵐ[volume] (fun z => E.pairing f * f.1 z ^ (E.p - 1)) ∧
    E.potential E.γ E.β f.1 =ᵐ[volume] (fun z => E.pairing f * f.2 z ^ (E.r - 1)) := by
  intro U V E_tot f
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hPp : E.P * E.p = E.P + 1 := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']; ring
  have hQr : E.Q * E.r = E.Q + 1 := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']; ring
  have hPpm : E.P * (E.p - 1) = 1 := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']
  have hQrm : E.Q * (E.r - 1) = 1 := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  obtain ⟨_, _, _, _, hint1, hint2, hM_pos, hE_eq⟩ := fiber_regular_and_energy E hx
  obtain ⟨hsol, hRegU, hRegV, _, _⟩ := solves_of_fiber E hx
  have hU_eq : ∀ y : Space n, y ≠ 0 → U y = ‖y‖ ^ (-E.a) * x.1 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [U, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hV_eq : ∀ y : Space n, y ≠ 0 → V y = ‖y‖ ^ (-E.b) * x.2 (Real.log ‖y‖) := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [V, physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [← mul_assoc, Real.rpow_def_of_pos hny, Real.rpow_def_of_pos hny, ← Real.exp_add]
    congr 2; ring
  have hU_nn : ∀ y, 0 ≤ U y := fun y => (physicalPairOfFields_nonneg E hx y).1
  have hV_nn : ∀ y, 0 ≤ V y := fun y => (physicalPairOfFields_nonneg E hx y).2
  have hx1p : ∀ t, 0 < x.1 t := hx.2.1.pos
  have hx2p : ∀ t, 0 < x.2 t := hx.2.2.1.pos
  have hEtot_eq : E_tot = (volume : Measure (Space n)).toSphere.real univ * ∫ t, x.1 t ^ (E.P + 1) := by
    have hrad : (fun y : Space n => U y ^ (E.P + 1)) =
        fun y => (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖) ^ (E.P + 1) := rfl
    change (∫ y : Space n, (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) ‖y‖) ^ (E.P + 1)) = _
    rw [integral_radial_log (fun r => (Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) r) ^ (E.P + 1))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hne : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, SecantSpectrum.standardPole_unit hn, mul_one,
        Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_pos t
    have hnorm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, SecantSpectrum.standardPole_unit hn, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hU_t : Secant.physical E.β (SecantSpectrum.unroll (E.a - E.β) x.1) (Real.exp t) =
        Real.exp (-E.a * t) * x.1 t := by
      have := hU_eq _ hne
      simpa only [U, physicalPairOfFields, hnorm, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos t),
        mul_comm t (-E.a)] using this
    dsimp only
    rw [hU_t, Real.mul_rpow (Real.exp_pos _).le (hx1p t).le, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + -E.a * t * (E.P + 1) = 0 by linear_combination -t * haP1,
      Real.exp_zero, one_mul]
  have hEtot_pos : 0 < E_tot := by
    rw [hEtot_eq]; exact mul_pos (surface_real_univ_pos hn) hM_pos
  have hVtot_eq : (∫ z : Space n, V z ^ (E.Q + 1)) = E_tot := by
    rw [hEtot_eq, hE_eq]
    change (∫ y : Space n, (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) ‖y‖) ^ (E.Q + 1)) = _
    rw [integral_radial_log (fun r => (Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) r) ^ (E.Q + 1))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hne : Real.exp t • SecantSpectrum.standardPole n ≠ 0 := by
      rw [← norm_pos_iff, norm_smul, SecantSpectrum.standardPole_unit hn, mul_one,
        Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_pos t
    have hnorm : ‖Real.exp t • SecantSpectrum.standardPole n‖ = Real.exp t := by
      rw [norm_smul, SecantSpectrum.standardPole_unit hn, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le]
    have hV_t : Secant.physical E.γ (SecantSpectrum.unroll (E.b - E.γ) x.2) (Real.exp t) =
        Real.exp (-E.b * t) * x.2 t := by
      have := hV_eq _ hne
      simpa only [V, physicalPairOfFields, hnorm, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos t),
        mul_comm t (-E.b)] using this
    dsimp only
    rw [hV_t, Real.mul_rpow (Real.exp_pos _).le (hx2p t).le, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, show (n : ℝ) * t + -E.b * t * (E.Q + 1) = 0 by linear_combination -t * hbQ1,
      Real.exp_zero, one_mul]
  have hf_nn : ∀ z, 0 ≤ f.1 z ∧ 0 ≤ f.2 z := fun z =>
    ⟨mul_nonneg (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
     mul_nonneg (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _)⟩
  have hmem_UP : MemLp (fun z => U z ^ E.P) (ENNReal.ofReal E.p) volume := by
    have h1 := hsol.2.1
    refine ⟨(hRegU.meas.pow_const E.P).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h2 : (∫⁻ z : Space n, ‖U z ^ E.P‖ₑ ^ E.p) = ∫⁻ z : Space n, ‖U z‖ₑ ^ (E.P + 1) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hU_nn z) _), Real.enorm_eq_ofReal (hU_nn z),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hU_nn z) _) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (hU_nn z) (by linarith), ← Real.rpow_mul (hU_nn z), hPp]
    rw [h2]
    have hU_lt := h1.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.P + 1)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.P + 1)] at hU_lt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.P + 1))).mp hU_lt |>.ne
  have hmem_VQ : MemLp (fun z => V z ^ E.Q) (ENNReal.ofReal E.r) volume := by
    have h1 := hsol.2.2.1
    refine ⟨(hRegV.meas.pow_const E.Q).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have h2 : (∫⁻ z : Space n, ‖V z ^ E.Q‖ₑ ^ E.r) = ∫⁻ z : Space n, ‖V z‖ₑ ^ (E.Q + 1) := by
      refine lintegral_congr fun z => ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hV_nn z) _), Real.enorm_eq_ofReal (hV_nn z),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hV_nn z) _) hr0.le,
        ENNReal.ofReal_rpow_of_nonneg (hV_nn z) (by linarith), ← Real.rpow_mul (hV_nn z), hQr]
    rw [h2]
    have hV_lt := h1.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (by linarith : 0 < E.Q + 1)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith : 0 ≤ E.Q + 1)] at hV_lt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity : 0 < 1 / (E.Q + 1))).mp hV_lt |>.ne
  have hunit : E.unitPair f := by
    refine ⟨hmem_UP.const_mul _, hmem_VQ.const_mul _, ?_, ?_⟩
    · have hrew : (fun z => |f.1 z| ^ E.p) = fun z => E_tot⁻¹ * U z ^ (E.P + 1) := by
        ext z
        rw [abs_of_nonneg (hf_nn z).1]
        change (E_tot ^ (-(1 / E.p)) * U z ^ E.P) ^ E.p = _
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
          ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hU_nn z), hPp,
          show -(1 / E.p) * E.p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one]
      rw [hrew, integral_const_mul, inv_mul_cancel₀ hEtot_pos.ne']
    · have hrew : (fun z => |f.2 z| ^ E.r) = fun z => E_tot⁻¹ * V z ^ (E.Q + 1) := by
        ext z
        rw [abs_of_nonneg (hf_nn z).2]
        change (E_tot ^ (-(1 / E.r)) * V z ^ E.Q) ^ E.r = _
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _),
          ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hV_nn z), hQr,
          show -(1 / E.r) * E.r = -1 by field_simp [hr0.ne'], Real.rpow_neg_one]
      rw [hrew, integral_const_mul, hVtot_eq, inv_mul_cancel₀ hEtot_pos.ne']
  have hpot_left : E.potential E.β E.γ f.2 =ᵐ[volume] fun z => E_tot ^ (-(1 / E.r)) * U z := by
    have hlin : ∀ z, E.potential E.β E.γ f.2 z = E_tot ^ (-(1 / E.r)) * E.potential E.β E.γ (fun y => V y ^ E.Q) z := fun z => by
      unfold Exponents.potential
      have hpull : (fun y => riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.γ) * f.2 y) =
          fun y => E_tot ^ (-(1 / E.r)) * (riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.γ) * V y ^ E.Q) := by
        ext y; dsimp only [f, optimizerOfFields, E_tot, V]; ring
      rw [hpull, integral_const_mul]; ring
    filter_upwards [hsol.2.2.2.1] with z hz
    rw [hlin z, ← hz]
  have hpot_right : E.potential E.γ E.β f.1 =ᵐ[volume] fun z => E_tot ^ (-(1 / E.p)) * V z := by
    have hlin : ∀ z, E.potential E.γ E.β f.1 z = E_tot ^ (-(1 / E.p)) * E.potential E.γ E.β (fun y => U y ^ E.P) z := fun z => by
      unfold Exponents.potential
      have hpull : (fun y => riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.β) * f.1 y) =
          fun y => E_tot ^ (-(1 / E.p)) * (riesz ((n : ℝ) - E.α) z y * ‖y‖ ^ (-E.β) * U y ^ E.P) := by
        ext y; dsimp only [f, optimizerOfFields, E_tot, U]; ring
      rw [hpull, integral_const_mul]; ring
    filter_upwards [hsol.2.2.2.2] with z hz
    rw [hlin z, ← hz]
  have hpair : E.pairing f = E_tot ^ (1 - 1 / E.p - 1 / E.r) := by
    unfold Exponents.pairing
    have hae : (fun z => f.1 z * E.potential E.β E.γ f.2 z) =ᵐ[volume]
        fun z => (E_tot ^ (-(1 / E.p)) * E_tot ^ (-(1 / E.r))) * U z ^ (E.P + 1) := by
      filter_upwards [hpot_left, volume.ae_ne (0 : Space n)] with z hz hne
      rw [hz]
      change E_tot ^ (-(1 / E.p)) * U z ^ E.P * (E_tot ^ (-(1 / E.r)) * U z) = _
      rw [Real.rpow_add_one (hRegU.pos z hne).ne']
      ring
    rw [integral_congr_ae hae, integral_const_mul, ← Real.rpow_add hEtot_pos,
      ← Real.rpow_add_one hEtot_pos.ne']
    congr 1; ring
  have hpair_pos : 0 < E.pairing f := hpair.symm ▸ Real.rpow_pos_of_pos hEtot_pos _
  have hEL1 : E.potential E.β E.γ f.2 =ᵐ[volume] fun z => E.pairing f * f.1 z ^ (E.p - 1) := by
    filter_upwards [hpot_left] with z hz
    rw [hz, hpair]
    change E_tot ^ (-(1 / E.r)) * U z =
      E_tot ^ (1 - 1 / E.p - 1 / E.r) * (E_tot ^ (-(1 / E.p)) * U z ^ E.P) ^ (E.p - 1)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hU_nn z) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hU_nn z), hPpm, Real.rpow_one,
      ← mul_assoc, ← Real.rpow_add hEtot_pos]
    congr 2
    field_simp [hp0.ne']; ring
  have hEL2 : E.potential E.γ E.β f.1 =ᵐ[volume] fun z => E.pairing f * f.2 z ^ (E.r - 1) := by
    filter_upwards [hpot_right] with z hz
    rw [hz, hpair]
    change E_tot ^ (-(1 / E.p)) * V z =
      E_tot ^ (1 - 1 / E.p - 1 / E.r) * (E_tot ^ (-(1 / E.r)) * V z ^ E.Q) ^ (E.r - 1)
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEtot_pos _).le (Real.rpow_nonneg (hV_nn z) _),
      ← Real.rpow_mul hEtot_pos.le, ← Real.rpow_mul (hV_nn z), hQrm, Real.rpow_one,
      ← mul_assoc, ← Real.rpow_add hEtot_pos]
    congr 2
    field_simp [hr0.ne']; ring
  exact ⟨hEtot_eq, hEtot_pos, hVtot_eq, hunit, hf_nn, hpair, hpair_pos, hEL1, hEL2⟩

theorem optimizerOfFields_extremal_and_orbit_of_solves_orbit {n : ℕ} (E : Exponents n)
    {x : TailsAndChart.Fields} (hx : x ∈ TailsAndChart.fiber (cylOfExponents E))
    {f_ext : Pair n} (hf_ext : E.extremal f_ext)
    (horb :
      let Cf := E.pairing f_ext
      let Ef := Cf ^ (-(n : ℝ) / (E.α - E.β - E.γ))
      E.orbit E.a E.b (physicalPairOfFields E x)
        (fun y => Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1),
         fun z => Ef ^ (1 / (E.Q + 1)) * f_ext.2 z ^ (E.r - 1))) :
    E.extremal (optimizerOfFields E x) ∧
    E.orbit ((n : ℝ) / E.p) ((n : ℝ) / E.r) (optimizerOfFields E x) f_ext := by
  have hid := Riesz.steinWeiss E.admissible
  have hp1 : 1 < E.p := hid.p_gt
  have hr1 : 1 < E.r := hid.r_gt
  have hp0 : 0 < E.p := zero_lt_one.trans hp1
  have hr0 : 0 < E.r := zero_lt_one.trans hr1
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hn : (0 : ℝ) < n := LiebExistence.dim_pos E
  have hαβγ : 0 < E.α - E.β - E.γ := by linarith [E.admissible.strict]
  have hhyper : 1 - 1 / E.p - 1 / E.r = -(E.α - E.β - E.γ) / (n : ℝ) := by
    have hh := E.admissible.hyperbola
    have hmul := congrArg (· * (n : ℝ)) hh
    field_simp [hn.ne'] at hmul ⊢
    linarith
  obtain ⟨hCf_eq, hCf_pos⟩ := extremal_pairing_eq_sharpConst E hf_ext
  set Cf := E.pairing f_ext
  set Ef := Cf ^ (-(n : ℝ) / (E.α - E.β - E.γ))
  have hEf_pos : 0 < Ef := Real.rpow_pos_of_pos hCf_pos _
  obtain ⟨_, hEtot_pos, _, hunit, hf_nn, hpair_x, hpair_x_pos, _, _⟩ := optimizerOfFields_props E hx
  set U := (physicalPairOfFields E x).1
  set V := (physicalPairOfFields E x).2
  set E_tot := ∫ z : Space n, U z ^ (E.P + 1)
  obtain ⟨ρ, hρ, x₀, hx₀, h1, h2⟩ := horb
  have hPpm1 : (E.p - 1) * (E.P + 1) = E.p := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']; ring
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hEtot_eq_Ef : E_tot = Ef := by
    have hL : (∫ y : Space n, (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) = Ef := by
      have hae : (fun y : Space n => (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) =ᵐ[volume]
          fun y => Ef * |f_ext.1 y| ^ E.p := by
        filter_upwards [hf_ext.2.1] with y hy
        rw [abs_of_nonneg hy.1, Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy.1 _),
          ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy.1, hPpm1,
          one_div_mul_cancel (show E.P + 1 ≠ 0 by linarith), Real.rpow_one]
      rw [integral_congr_ae hae, integral_const_mul, hf_ext.1.2.2.1, mul_one]
    have hR : (∫ y : Space n, (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) = E_tot := by
      have hU_nn : ∀ y, 0 ≤ U y := fun y => (physicalPairOfFields_nonneg E hx y).1
      have hae : (fun y : Space n => (Ef ^ (1 / (E.P + 1)) * f_ext.1 y ^ (E.p - 1)) ^ (E.P + 1)) =ᵐ[volume]
          fun y => ρ ^ (n : ℝ) * U (ρ • (y - x₀)) ^ (E.P + 1) := by
        filter_upwards [h1] with y hy
        rw [hy, Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (hU_nn _), ← Real.rpow_mul hρ.le, haP1]
      rw [integral_congr_ae hae, integral_const_mul]
      have hsub : (∫ y : Space n, U (ρ • (y - x₀)) ^ (E.P + 1)) =
          ∫ y : Space n, U (ρ • y) ^ (E.P + 1) :=
        integral_sub_right_eq_self (fun y => U (ρ • y) ^ (E.P + 1)) x₀
      rw [hsub, Measure.integral_comp_smul_of_nonneg (hR := hρ.le) volume (fun z => U z ^ (E.P + 1)) ρ]
      have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
      rw [hdim, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]
    exact hR.symm.trans hL
  have hpair_eq : E.pairing (optimizerOfFields E x) = Cf := by
    rw [hpair_x, hEtot_eq_Ef, hhyper]
    dsimp only [Ef]
    rw [← Real.rpow_mul hCf_pos.le]
    have hexp : -(n : ℝ) / (E.α - E.β - E.γ) * (-(E.α - E.β - E.γ) / (n : ℝ)) = 1 := by
      field_simp [hαβγ.ne', hn.ne']
    rw [hexp, Real.rpow_one]
  have hext_x : E.extremal (optimizerOfFields E x) := by
    refine ⟨hunit, ae_of_all _ hf_nn, fun g hg => ?_⟩
    rw [hpair_eq]
    exact hf_ext.2.2 g hg
  have haP : E.a * E.P = (n : ℝ) / E.p := by
    unfold Exponents.a Exponents.P; field_simp [(sub_pos.mpr hp1).ne', hp0.ne']; ring
  have hbQ : E.b * E.Q = (n : ℝ) / E.r := by
    unfold Exponents.b Exponents.Q; field_simp [(sub_pos.mpr hr1).ne', hr0.ne']; ring
  have hPpm : (E.p - 1) * E.P = 1 := by unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne']
  have hQrm : (E.r - 1) * E.Q = 1 := by unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne']
  have hPp_inv : 1 / (E.P + 1) * E.P = 1 / E.p := by
    unfold Exponents.P; field_simp [(sub_pos.mpr hp1).ne', hp0.ne']; ring
  have hQr_inv : 1 / (E.Q + 1) * E.Q = 1 / E.r := by
    unfold Exponents.Q; field_simp [(sub_pos.mpr hr1).ne', hr0.ne']; ring
  refine ⟨hext_x, ρ, hρ, x₀, hx₀, ?_, ?_⟩
  · filter_upwards [h1, hf_ext.2.1] with y hy hy_nn
    have hU_nn : 0 ≤ U (ρ • (y - x₀)) := (physicalPairOfFields_nonneg E hx _).1
    have hpow := congrArg (fun t => E_tot ^ (-(1 / E.p)) * t ^ E.P) hy
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy_nn.1 _),
      ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy_nn.1, hPpm, Real.rpow_one, hPp_inv,
      ← hEtot_eq_Ef, ← mul_assoc, ← Real.rpow_add hEtot_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le hU_nn, ← Real.rpow_mul hρ.le, haP] at hpow
    change f_ext.1 y = ρ ^ ((n : ℝ) / E.p) * (E_tot ^ (-(1 / E.p)) * U (ρ • (y - x₀)) ^ E.P)
    linarith
  · filter_upwards [h2, hf_ext.2.1] with y hy hy_nn
    have hV_nn : 0 ≤ V (ρ • (y - x₀)) := (physicalPairOfFields_nonneg E hx _).2
    have hpow := congrArg (fun t => E_tot ^ (-(1 / E.r)) * t ^ E.Q) hy
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hEf_pos _).le (Real.rpow_nonneg hy_nn.2 _),
      ← Real.rpow_mul hEf_pos.le, ← Real.rpow_mul hy_nn.2, hQrm, Real.rpow_one, hQr_inv,
      ← hEtot_eq_Ef, ← mul_assoc, ← Real.rpow_add hEtot_pos, neg_add_cancel, Real.rpow_zero, one_mul,
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le hV_nn, ← Real.rpow_mul hρ.le, hbQ] at hpow
    change f_ext.2 y = ρ ^ ((n : ℝ) / E.r) * (E_tot ^ (-(1 / E.r)) * V (ρ • (y - x₀)) ^ E.Q)
    linarith

theorem center_solves_to_fiber {n : ℕ} (E : Exponents n) {u : Pair n} (hu : E.solves u)
    {x₁ : Space n} {U V : Space n → ℝ}
    (hU_ae : (fun y => u.1 (y + x₁)) =ᵐ[volume] U)
    (hV_ae : (fun y => u.2 (y + x₁)) =ᵐ[volume] V)
    (hRegU : MovingPlanes.Regular U) (hRegV : MovingPlanes.Regular V)
    (hrow1 : MovingPlanes.Row ((n : ℝ) - E.α) E.β E.γ E.Q U V)
    (hrow2 : MovingPlanes.Row ((n : ℝ) - E.α) E.γ E.β E.P V U)
    (hUr : MovingPlanes.RadialStrict U) (hVr : MovingPlanes.RadialStrict V) :
    ∃ z ∈ TailsAndChart.fiber (cylOfExponents E), ∃ ρ > (0 : ℝ),
      (∀ᵐ y : Space n, u.1 y = ρ ^ E.a * (physicalPairOfFields E z).1 (ρ • (y - x₁))) ∧
      (∀ᵐ y : Space n, u.2 y = ρ ^ E.b * (physicalPairOfFields E z).2 (ρ • (y - x₁))) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have he : ‖SecantSpectrum.standardPole n‖ = 1 := SecantSpectrum.standardPole_unit hn
  have hid := Riesz.steinWeiss E.admissible
  have hP0 : 0 < E.P := hid.P_pos
  have hQ0 : 0 < E.Q := hid.Q_pos
  have hA0 : 0 < E.a - E.β := hid.A_pos
  have hB0 : 0 < E.b - E.γ := hid.B_pos
  have hAB : E.a - E.β + (E.b - E.γ) = (n : ℝ) - E.α := hid.sumAB
  have hl : 0 < (n : ℝ) - E.α := sub_pos.mpr E.admissible.subdim
  have hln : (n : ℝ) - E.α < n := sub_lt_self _ E.admissible.order
  have haP1 : E.a * (E.P + 1) = (n : ℝ) := by
    unfold Exponents.a; field_simp [(show 0 < E.P + 1 by linarith).ne']
  have hbQ1 : E.b * (E.Q + 1) = (n : ℝ) := by
    unfold Exponents.b; field_simp [(show 0 < E.Q + 1 by linarith).ne']
  have hmemU : MemLp U (ENNReal.ofReal (E.P + 1)) volume :=
    (hu.2.1.comp_measurePreserving (measurePreserving_add_right volume x₁)).ae_eq hU_ae
  have hmemV : MemLp V (ENNReal.ofReal (E.Q + 1)) volume :=
    (hu.2.2.1.comp_measurePreserving (measurePreserving_add_right volume x₁)).ae_eq hV_ae
  obtain ⟨hpfU, hpfV⟩ := MovingPlanes.profiles_of_radial E he hRegU hRegV hrow1 hrow2 hUr hVr hmemU hmemV
  obtain ⟨u₀, hu₀⟩ := hpfU.2.2.2.1
  obtain ⟨v₀, hv₀⟩ := hpfV.2.2.2.1
  have hu₀_pos : ∀ t, 0 < u₀ t := fun t => by rw [hu₀]; exact hpfU.1 t
  have hv₀_pos : ∀ t, 0 < v₀ t := fun t => by rw [hv₀]; exact hpfV.1 t
  have hint_u₀ : Integrable (fun t => u₀ t ^ (E.P + 1)) volume := by
    simpa only [hu₀] using hpfU.2.2.2.2.2.2.2.1 (E.P + 1) (by linarith)
  have hrr1 := (MovingPlanes.radial_row (a := E.a) (b := E.b) (Q := E.Q) he hl hln hA0 hB0
    E.admissible.right hQ0 hAB (by linear_combination hbQ1.symm) hRegU hRegV hVr hrow1).2
  have hrr2 := (MovingPlanes.radial_row (a := E.b) (b := E.a) (Q := E.P) he hl hln hB0 hA0
    E.admissible.left hP0 (by linarith) (by linear_combination haP1.symm) hRegV hRegU hUr hrow2).2
  have heq1 : ∀ t, u₀ t = ∫ z, (cylOfExponents E).G z * v₀ (t - z) ^ E.Q := fun t => by
    have h1 := congrFun hrr1 t
    rw [← hu₀] at h1
    dsimp only [MovingPlanes.lag] at h1
    simp_rw [← hv₀] at h1
    rw [h1, ← integral_sub_left_eq_self (fun z => (cylOfExponents E).G z * v₀ (t - z) ^ E.Q) volume t]
    simp_rw [sub_sub_cancel]; rfl
  have heq2 : ∀ y, v₀ y = ∫ z, (cylOfExponents E).G z * u₀ (y + z) ^ E.P := fun y => by
    have h2 := congrFun hrr2 y
    rw [← hv₀] at h2
    dsimp only [MovingPlanes.lag] at h2
    simp_rw [← hu₀] at h2
    have hrev_int : (∫ t, MovingPlanes.sphericalLag ((n : ℝ) - E.α) (E.b - E.γ) (E.a - E.β)
          (SecantSpectrum.standardPole n) (y - t) * u₀ t ^ E.P) =
        ∫ t, (cylOfExponents E).G (t - y) * u₀ t ^ E.P := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      congr 1
      have hrev := sphericalLag_rev ((n : ℝ) - E.α) (E.a - E.β) (E.b - E.γ) (SecantSpectrum.standardPole n) (y - t)
      simpa only [TailsAndChart.rev, neg_sub, cylOfExponents] using hrev.symm
    rw [h2, hrev_int, ← integral_sub_right_eq_self (fun z => (cylOfExponents E).G z * u₀ (y + z) ^ E.P) y]
    simp_rw [add_sub_cancel]
  obtain ⟨h, hz_mem⟩ := exists_shift_mem_fiber E hu₀_pos hv₀_pos heq1 heq2 hint_u₀
  let z : TailsAndChart.Fields := (shiftC0 h u₀, shiftC0 h v₀)
  have hphys1 : ∀ y : Space n, y ≠ 0 → (physicalPairOfFields E (u₀, v₀)).1 y = U y := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [hu₀]
    unfold MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [Real.exp_log hny, ← mul_assoc, Real.rpow_def_of_pos hny, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    have h0 : Real.log ‖y‖ * -E.β + -((E.a - E.β) * Real.log ‖y‖) + E.a * Real.log ‖y‖ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
    exact hUr.1 (by rw [norm_smul, Real.norm_of_nonneg hny.le, he, mul_one])
  have hphys2 : ∀ y : Space n, y ≠ 0 → (physicalPairOfFields E (u₀, v₀)).2 y = V y := fun y hy => by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [physicalPairOfFields, Secant.physical, Secant.factor, SecantSpectrum.unroll]
    rw [hv₀]
    unfold MovingPlanes.logRay Secant.cylinder MovingPlanes.ray
    rw [Real.exp_log hny, ← mul_assoc, Real.rpow_def_of_pos hny, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    have h0 : Real.log ‖y‖ * -E.γ + -((E.b - E.γ) * Real.log ‖y‖) + E.b * Real.log ‖y‖ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
    exact hVr.1 (by rw [norm_smul, Real.norm_of_nonneg hny.le, he, mul_one])
  have hu1_shift : u.1 =ᵐ[volume] fun y => U (y - x₁) := by
    have := (measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae_eq_comp hU_ae
    filter_upwards [this] with y hy
    simpa only [Function.comp_apply, sub_add_cancel] using hy
  have hu2_shift : u.2 =ᵐ[volume] fun y => V (y - x₁) := by
    have := (measurePreserving_sub_right volume x₁).quasiMeasurePreserving.ae_eq_comp hV_ae
    filter_upwards [this] with y hy
    simpa only [Function.comp_apply, sub_add_cancel] using hy
  refine ⟨z, hz_mem, Real.exp (-h), Real.exp_pos (-h), ?_, ?_⟩
  · have hsh := (physicalPairOfFields_shift E h u₀ v₀).1
    filter_upwards [hu1_shift, volume.ae_ne x₁] with y hy hne
    have hne' : Real.exp (-h) • (y - x₁) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hne)
    have hstep := hsh (Real.exp (-h) • (y - x₁)) hne'
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, hphys1 _ (sub_ne_zero.mpr hne)] at hstep
    have hcan : Real.exp (-h) ^ E.a * Real.exp h ^ E.a = 1 := by
      rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
    have hmul := congrArg (Real.exp (-h) ^ E.a * ·) hstep
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hy.trans hmul.symm
  · have hsh := (physicalPairOfFields_shift E h u₀ v₀).2
    filter_upwards [hu2_shift, volume.ae_ne x₁] with y hy hne
    have hne' : Real.exp (-h) • (y - x₁) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hne)
    have hstep := hsh (Real.exp (-h) • (y - x₁)) hne'
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul, hphys2 _ (sub_ne_zero.mpr hne)] at hstep
    have hcan : Real.exp (-h) ^ E.b * Real.exp h ^ E.b = 1 := by
      rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
    have hmul := congrArg (Real.exp (-h) ^ E.b * ·) hstep
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hy.trans hmul.symm

end SegmentProof

/-!
# Logarithmic extraction for the radial HLS operator

The finite input and output change measure at every index. All singular
values are taken after transporting to a common Hilbert space.
-/

open MeasureTheory Set Filter Real InnerProductSpace
open scoped Topology ENNReal NNReal RealInnerProductSpace
open LeftEdge Compactness

/-- A common reparametrization of the two radii, allowing an arbitrary
dilation of each member of a median-normalized sequence. -/
structure Coord where
  val : ℝ → ℝ
  inv : ℝ → ℝ
  mv : Measurable val
  mi : Measurable inv
  left : Function.LeftInverse inv val

def exponential : Coord := ⟨exp,log,measurable_exp,measurable_log,log_exp⟩

def offset (h : ℝ) : Coord where
  val t := exp (t+h)
  inv r := log r - h
  mv := by fun_prop
  mi := by fun_prop
  left t := by simp

/-- Push forward a square density under a radial coordinate. -/
def radial (h : ℝ → ℝ) (r : Coord := exponential) : Measure ℝ :=
  (volume.withDensity (fun t => ENNReal.ofReal (h t ^ 2))).map r.val

structure LogChart (μ : Measure ℝ) (h : ℝ → ℝ) (r : Coord := exponential) where
  U : Riesz.L2 μ ≃ₗᵢ[ℝ] Line
  apply : ∀ f, ∀ᵐ t, U f t = h t * f (r.val t)

section Charts
variable {r : Coord} {μ ν : Measure ℝ} {h k : ℝ → ℝ}

def logChart (hm : Measurable h) (hp : ∀ t, 0 < h t) (eq : μ = radial h r) :
    LogChart μ h r := by
  let m := (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (h t ^ 2))
  have e : MeasurePreserving r.val m μ := ⟨r.mv,eq.symm⟩
  have l : MeasurePreserving r.inv μ m := by
    refine ⟨r.mi,?_⟩
    rw [← e.map_eq, Measure.map_map r.mi r.mv,
      show r.inv ∘ r.val = id from funext r.left,Measure.map_id]
  let i : Riesz.L2 μ →ₗᵢ[ℝ] Riesz.L2 m := Lp.compMeasurePreservingₗᵢ ℝ _ e
  have hi : Function.Surjective i := by
    intro f
    refine ⟨Lp.compMeasurePreserving _ l f,?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving _ l f) e,
      e.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f l)] with t ht ht'
    exact ht.trans (ht'.trans (congrArg f (r.left t)))
  have hm' : Measurable (fun t => h t ^ 2) := by fun_prop
  have ha : volume ≪ m := withDensity_absolutelyContinuous' hm'.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun t => ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (hp _) 2))
  let b := lpWeightEquiv (base := volume) hm' (fun t => pow_pos (hp t) 2)
  refine ⟨(LinearIsometryEquiv.ofSurjective i hi).trans b,?_⟩
  intro f
  filter_upwards [lpWeightEquiv_ae hm' (fun t => pow_pos (hp t) 2) (i f),
    ha.ae_le (Lp.coeFn_compMeasurePreserving f e)] with t ht he
  rw [Real.sqrt_sq (hp t).le] at ht
  exact ht.trans (congrArg (h t * ·) he)

theorem LogChart.unit [IsProbabilityMeasure μ] (X : LogChart μ h r)
    (hm : Measurable h) (hp : ∀ t, 0 < h t) (eq : μ = radial h r) :
    X.U (Riesz.unitFn μ) =ᵐ[volume] h := by
  have a (p : ℝ → Prop) (ha : ∀ᵐ x ∂μ, p x) : ∀ᵐ t, p (r.val t) := by
    rw [eq,radial,(r.mv.measurableEmbedding r.left.injective).ae_map_iff,
      ae_withDensity_iff (show Measurable (fun t => ENNReal.ofReal (h t ^ 2)) by fun_prop)] at ha
    exact ha.mono fun t ht => ht (ENNReal.ofReal_pos.mpr (pow_pos (hp t) 2)).ne'
  filter_upwards [X.apply (Riesz.unitFn μ),a _ (Riesz.unit_ae (μ := μ))] with t hx hy
  rw [hx,hy,mul_one]

/-- Transport from a log kernel to radial coordinates, including infinite
input mass. The formula for the kernel can ignore diagonal values. -/
theorem LogChart.transport (X : LogChart μ h r) (Y : LogChart ν k r)
    (hx : μ = radial h r) (hy : ν = radial k r) (mk : Measurable k) (ph : ∀ t, 0 < h t)
    {K L : Kernel} {A : Op} (rep : Riesz.Represents A L)
    (link : ∀ t s, t ≠ s → h t * k s * K (r.val t) (r.val s) = L t s) :
    Riesz.Represents (isoCLM X.U.symm ∘L A ∘L isoCLM Y.U) K := by
  have emb := r.mv.measurableEmbedding r.left.injective
  have e : MeasurePreserving r.val (volume.withDensity
    (fun s => ENNReal.ofReal (k s ^ 2))) ν := ⟨r.mv,hy.symm⟩
  have ae_exp {p : ℝ → Prop} (a : ∀ᵐ t : ℝ, p (r.val t)) : ∀ᵐ r ∂μ, p r := by
    rw [hx,radial,emb.ae_map_iff]
    exact a.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hd : Measurable (fun s => ENNReal.ofReal (k s ^ 2)) := by fun_prop
  have ht : ∀ᵐ s : ℝ, ENNReal.ofReal (k s ^ 2) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  intro f
  apply ae_exp
  filter_upwards [rep (Y.U f),X.apply (X.U.symm (A (Y.U f)))] with t hL hout
  let g (y : ℝ) := K (r.val t) y * f y
  have hj := ph t
  have eq : (fun s => (ENNReal.ofReal (k s ^ 2)).toReal • g (r.val s)) =ᵐ[volume]
      (fun s => (h t)⁻¹ * (L t s * Y.U f s)) := by
    filter_upwards [Y.apply f,volume.ae_ne t] with s hs hne
    rw [hs,← link t s (Ne.symm hne),ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    unfold g
    field_simp
  constructor
  · exact (e.integrable_comp_emb emb (g := g)).mp
      ((integrable_withDensity_iff_integrable_smul' hd ht).mpr
        ((hL.1.const_mul _).congr eq.symm))
  · change X.U.symm (A (Y.U f)) (r.val t) = ∫ r, g r ∂ν
    rw [LinearIsometryEquiv.apply_symm_apply] at hout
    rw [← e.integral_comp emb,integral_withDensity_eq_integral_toReal_smul hd ht,
      integral_congr_ae eq,integral_const_mul,← hL.2,hout,inv_mul_cancel_left₀ hj.ne']

end Charts


section Finite

/-- Finite probability laws of §5.1. The common energy is m², the raw
left factor is √(R/w), the raw right factor is exp(-εs/2) B^((Q-1)/2). -/
structure ShellLaw (r : Coord) (D : Global.RadialData) (k A b w B : ℝ → ℝ) (ε m : ℝ) : Prop where
  mass : 0 < m
  eps : 0 < ε
  pa : ∀ t, 0 < A t
  pb : ∀ s, 0 < b s
  pw : ∀ t, 0 < w t
  pB : ∀ s, 0 < B s
  ma : Measurable A
  mb : Measurable b
  mw : Measurable w
  mB : Measurable B
  left : D.μ = radial (fun t => A t * w t / m) r
  right : D.ν = radial (fun s => √ε * b s * B s / m) r
  kernel : ∀ t s, t ≠ s → D.K (r.val t) (r.val s) = m^2 * k (t-s) / (w t * B s)

variable {r : Coord} {D : Global.RadialData} {k A b w B : ℝ → ℝ} {ε m : ℝ}

def ShellLaw.X (d : ShellLaw r D k A b w B ε m) :
    LogChart D.μ (fun t => A t * w t / m) r :=
  logChart ((d.ma.mul d.mw).div_const _) (fun t =>
    div_pos (mul_pos (d.pa t) (d.pw t)) d.mass) d.left

def ShellLaw.Y (d : ShellLaw r D k A b w B ε m) :
    LogChart D.ν (fun s => √ε * b s * B s / m) r :=
  logChart (((measurable_const.mul d.mb).mul d.mB).div_const _) (fun t =>
    div_pos (mul_pos (mul_pos (sqrt_pos.mpr d.eps) (d.pb t)) (d.pB t)) d.mass) d.right

def ShellLaw.vector (d : ShellLaw r D k A b w B ε m) : Line :=
  m • d.X.U (@Riesz.unitFn D.μ D.probμ)

theorem ShellLaw.root (d : ShellLaw r D k A b w B ε m) :
    ∀ᵐ t, d.vector t = A t * w t := by
  let _ := D.probμ
  have h := d.X.unit ((d.ma.mul d.mw).div_const _)
    (fun t => div_pos (mul_pos (d.pa t) (d.pw t)) d.mass) d.left
  filter_upwards [h,Lp.coeFn_smul m (d.X.U (Riesz.unitFn D.μ))] with t ht he
  unfold vector
  rw [he,Pi.smul_apply,smul_eq_mul,ht,mul_div_cancel₀ _ d.mass.ne']

theorem ShellLaw.action (d : ShellLaw r D k A b w B ε m) {N : Op}
    (hN : Riesz.Represents N (fun t s => A t * b s * k (t-s))) (x : Riesz.L2 D.ν) :
    √ε • N (d.Y.U x) = d.X.U (D.C x) := by
  have h : isoCLM d.X.U.symm ∘L (√ε • N) ∘L isoCLM d.Y.U = D.C := by
    refine representsGen_eq ?_ D.reprC
    apply d.X.transport d.Y d.left d.right (((measurable_const.mul d.mb).mul d.mB).div_const _)
      (fun t => div_pos (mul_pos (d.pa t) (d.pw t)) d.mass) (representsGen_smul hN _)
    intro t s ne
    rw [d.kernel t s ne]
    have pm := d.mass
    have pw := d.pw t
    have pB := d.pB s
    field_simp
  rw [← h]
  exact (d.X.U.apply_symm_apply _).symm

theorem ShellLaw.center (d : ShellLaw r D k A b w B ε m) (x : Riesz.L2 D.ν) :
    off d.vector (d.X.U (D.C x)) = d.X.U (deflated D x) := by
  let _ := D.probμ
  let _ := D.probν
  let u := Riesz.unitFn D.μ
  let v := Riesz.unitFn D.ν
  have hu : ⟪u,u⟫ = 1 := by
    rw [Riesz.unit_inner,integral_congr_ae (Riesz.unit_ae (μ := D.μ)),integral_const,
      probReal_univ,smul_eq_mul,mul_one]
  have hv : ⟪u,D.C x⟫ = ⟪v,x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,Riesz.col_unit D.law D.measurable
      (D.positive.mono fun _ hh => hh.mono fun _ h => h.le) D.reprC]
  change d.X.U (D.C x) - (‖m • d.X.U u‖^2)⁻¹ •
    (⟪m • d.X.U u,d.X.U (D.C x)⟫ • m • d.X.U u) =
    d.X.U (D.C x - ⟪v,x⟫ • u)
  rw [map_sub,map_smul,← real_inner_self_eq_norm_sq,real_inner_smul_left,
    real_inner_smul_right,d.X.U.inner_map_map,hu,real_inner_smul_left,d.X.U.inner_map_map,
    hv,smul_smul,smul_smul]
  have pm := d.mass
  congr 2
  field_simp

/-- Inverse identification of the first two nonconstant singular values
using only the finite physical marginals, kernel and Morse normalization. -/
theorem ShellLaw.finite (d : ShellLaw r D k A b w B ε m) {N : Op}
    (hN : Riesz.Represents N (fun t s => A t * b s * k (t-s))) {p : ℝ}
    (hp : 0 < p) (hm : p * D.second = 1)
    {μ η : Measure ℝ} (U : Riesz.L2 η ≃ₗᵢ[ℝ] Line) (V : Riesz.L2 μ ≃ₗᵢ[ℝ] Line) :
    FiniteChart (isoCLM V.symm ∘L projectedOp (√(p*ε)) d.vector N ∘L isoCLM U)
      (p * D.third) := by
  refine ⟨D,p,d.Y.U.trans U.symm,d.X.U.trans V.symm,hp,hm,rfl,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let y := d.Y.U.symm (U x)
  have eq : √ε • N (U x) = d.X.U (D.C y) := by
    simpa only [y,LinearIsometryEquiv.apply_symm_apply] using d.action hN y
  change V.symm (√(p*ε) • off d.vector (N (U x))) =
    √p • V.symm (d.X.U (deflated D y))
  rw [sqrt_mul hp.le,mul_smul,← map_smul,eq,d.center,map_smul]

end Finite


theorem radial_translate (h : ℝ → ℝ) (σ : ℝ) :
    radial h = radial (fun t => h (t+σ)) (offset σ) := by
  ext s hs
  rw [radial,radial,Measure.map_apply exponential.mv hs,Measure.map_apply (offset σ).mv hs,
    withDensity_apply _ (exponential.mv hs),withDensity_apply _ ((offset σ).mv hs),
    ← lintegral_indicator (exponential.mv hs),← lintegral_indicator ((offset σ).mv hs)]
  conv_lhs => rw [← lintegral_add_right_eq_self _ σ]
  rfl

section Limits

/-- Helly selection on all log radii. The exponents may vary. -/
theorem helly {w : ℕ → ℝ → ℝ} {P : ℕ → ℝ} (hw : ∀ i t, 0 < w i t)
    (le : ∀ i t, w i t ≤ 1) (anti : ∀ i, Antitone (w i)) (hp : ∀ i, 0 < P i) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono φ ∧ Antitone f ∧
      (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
      ∀ t, Tendsto (fun j => w (φ j) t ^ P (φ j)) atTop (𝓝 (f t)) := by
  let F (i : ℕ) (t : ℝ) : Icc (0:ℝ) 1 := ⟨w i t ^ P i, (rpow_pos_of_pos (hw i t) _).le,
    rpow_le_one (hw i t).le (le i t) (hp i).le⟩
  have d (i) : Antitone (F i) := fun _ _ h =>
    Real.rpow_le_rpow (hw i _).le (anti i h) (hp i).le
  obtain ⟨φ,f,hφ,hf,lim⟩ := GradientFlows.helly_selection F d
  exact ⟨φ,fun x => (f x).val,hφ,fun _ _ h => hf h,fun t => (f t).property,
    fun t => (continuous_subtype_val.tendsto _).comp (lim t)⟩

/-- The error in replacing log by its tangent is harmless even for
sequences hitting the base point infinitely often. -/
theorem power_limit {w P ε : ℕ → ℝ} {l p : ℝ} (hw : ∀ i, 0 < w i)
    (he : ∀ i, 0 < ε i) (hz : Tendsto ε atTop (𝓝 0))
    (hp : Tendsto (fun i => P i * ε i) atTop (𝓝 p))
    (hs : Tendsto (fun i => (w i - 1)/ε i) atTop (𝓝 l)) :
    Tendsto w atTop (𝓝 1) ∧ Tendsto (fun i => w i ^ P i) atTop (𝓝 (exp (p*l))) := by
  have h : Tendsto w atTop (𝓝 1) := by
    have a := (hs.mul hz).add_const 1
    rw [mul_zero, zero_add] at a
    exact a.congr fun i => by rw [div_mul_cancel₀ _ (he i).ne',sub_add_cancel]
  let f := Function.update (fun x => (log x - log 1) / (x - 1)) 1 (1:ℝ)⁻¹
  have hf : Tendsto f (𝓝 1) (𝓝 1) := by
    simpa only [f,Function.update_self,inv_one] using
      (Real.hasDerivAt_log one_ne_zero).continuousAt_div.tendsto
  have z := (hp.mul hs).mul (hf.comp h)
  rw [mul_one] at z
  refine ⟨h,((Real.continuous_exp.tendsto _).comp z).congr fun i => ?_⟩
  simp only [Function.comp_apply, Real.rpow_def_of_pos (hw _)]
  by_cases hn : w i = 1
  · simp [hn]
  · rw [show f (w i) = _ from Function.update_of_ne hn _ _,Real.log_one,sub_zero]
    have a := he i
    have b := sub_ne_zero.mpr hn
    congr 1
    field_simp

theorem reverse_split {ρ : ℝ → ℝ} {C : ℝ} (k : ℝ → ℝ)
    (hg : Integrable (residual k)) (hr : Integrable ρ) (hm : Measurable ρ)
    (bound : ∀ x, ‖ρ x‖ ≤ C) (t : ℝ) :
    Integrable (fun z => k z * ρ (t+z)) ∧
    revConv k ρ t = prim ρ t + revConv (residual k) ρ t := by
  let h (x : ℝ) := (Iio t).indicator ρ x
  have line : Integrable h := hr.indicator measurableSet_Iio
  have lag : Integrable (fun z => residual k z * ρ (t+z)) :=
    hg.mul_bdd (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => bound _)
  have e : (fun z => k z * ρ (t+z)) =
      fun z => h (t+z) + residual k z * ρ (t+z) := by
    funext z
    simp only [h, Set.indicator, mem_Iio, show t + z < t ↔ z < 0 by constructor <;> intro h₀ <;> linarith, LeftEdge.residual]
    split <;> ring
  refine ⟨e.symm ▸ (line.comp_add_left t).add lag,?_⟩
  rw [revConv, e, integral_add (line.comp_add_left t) lag,
    integral_add_left_eq_self h t, show (∫ x, h x) = prim ρ t from integral_indicator measurableSet_Iio]
  rfl

variable {k : ℝ → ℝ} {ρ : ℕ → ℝ → ℝ} {r E : ℝ → ℝ} {C : ℝ}

/-- Densities controlled by one bounded integrable function. -/
structure Control (ρ : ℕ → ℝ → ℝ) (r E : ℝ → ℝ) (C : ℝ) : Prop where
  meas : ∀ j, Measurable (ρ j)
  point : ∀ t, Tendsto (fun j => ρ j t) atTop (𝓝 (r t))
  major : ∀ j t, ‖ρ j t‖ ≤ E t
  integ : Integrable E
  bounded : ∀ t, E t ≤ C
  tail : Tendsto E atTop (𝓝 0)

theorem Control.limit (d : Control ρ r E C) :
    Measurable r ∧ Integrable r ∧ (∀ t, ‖r t‖ ≤ C) ∧
      Tendsto (fun j => ∫ t, ‖ρ j t - r t‖) atTop (𝓝 0) := by
  have m := measurable_of_tendsto_metrizable' atTop d.meas (tendsto_pi_nhds.mpr d.point)
  have h (t) := le_of_tendsto (d.point t).norm (Eventually.of_forall (fun i => d.major i t))
  refine ⟨m,d.integ.mono' m.aestronglyMeasurable (ae_of_all _ h),fun t => (h t).trans
    (d.bounded t),?_⟩
  have a := tendsto_integral_of_dominated_convergence (F := fun j t => ‖ρ j t - r t‖)
    (f := fun _ => (0:ℝ)) (fun t => E t + E t)
    (fun j => ((d.meas j |>.sub m).norm).aestronglyMeasurable)
    (d.integ.add d.integ) (fun j => ae_of_all _ fun t => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (d.major _ _) (h _)))
    (ae_of_all _ fun t => by simpa using ((d.point t).sub_const (r t)).norm)
  simpa only [integral_zero] using a

theorem Control.potential (d : Control ρ r E C) (hg : Integrable (residual k)) (t : ℝ) :
    Tendsto (fun j => revConv k (ρ j) t) atTop (𝓝 (revConv k r t)) := by
  have m := d.limit.1
  have i (j) := d.integ.mono' (d.meas j).aestronglyMeasurable (ae_of_all _ (d.major j))
  have b (j t) := (d.major j t).trans (d.bounded _)
  have h : Tendsto (fun j => prim (ρ j) t) atTop (𝓝 (prim r t)) :=
    tendsto_integral_of_dominated_convergence E
      (fun j => (d.meas j).aestronglyMeasurable) d.integ.integrableOn
      (fun j => ae_of_all _ (d.major j)) (ae_of_all _ d.point)
  have a : Tendsto (fun j => revConv (residual k) (ρ j) t) atTop
      (𝓝 (revConv (residual k) r t)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖residual k z‖ * C)
      (fun j => hg.aestronglyMeasurable.mul
        ((d.meas j).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (hg.norm.mul_const _) (fun j => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b j _) (norm_nonneg _))
      (ae_of_all _ fun z => (d.point _).const_mul _)
  rw [(reverse_split k hg d.limit.2.1 m d.limit.2.2.1 t).2]
  exact (h.add a).congr fun j => (reverse_split k hg (i j) (d.meas j) (b j) t).2.symm



/-- Uniform far field on moving rays. In particular x/εⱼ need not stay
in any fixed window of convergence of the original sequence. -/
theorem Control.far (d : Control ρ r E C) (hg : Integrable (residual k))
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun j => revConv k (ρ j) (x j)) atTop (𝓝 (∫ t, r t)) := by
  have i (j) := d.integ.mono' (d.meas j).aestronglyMeasurable (ae_of_all _ (d.major j))
  have b (j t) := (d.major j t).trans (d.bounded _)
  have h : Tendsto (fun j => prim (ρ j) (x j)) atTop (𝓝 (∫ t, r t)) := by
    simp only [prim,← integral_indicator measurableSet_Iio]
    refine tendsto_integral_of_dominated_convergence E
      (fun j => ((d.meas j).indicator measurableSet_Iio).aestronglyMeasurable)
      d.integ (fun j => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (d.major _ _)
    · refine (d.point t).congr' ?_
      filter_upwards [hx.eventually (eventually_gt_atTop t)] with j hj
      exact (indicator_of_mem (mem_Iio.mpr hj) _).symm
  have a : Tendsto (fun j => revConv (residual k) (ρ j) (x j)) atTop (𝓝 0) := by
    have l (z : ℝ) : Tendsto (fun j => ρ j (x j+z)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun i => d.major i _) (d.tail.comp (tendsto_atTop_add_const_right _ z hx))
    have z := tendsto_integral_of_dominated_convergence
      (F := fun j z => residual k z * ρ j (x j+z)) (f := fun _ => (0:ℝ))
      (fun z => ‖residual k z‖ * C)
      (fun j => hg.aestronglyMeasurable.mul
        ((d.meas j).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (hg.norm.mul_const _) (fun j => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b j _) (norm_nonneg _))
      (ae_of_all _ fun y => by simpa using (l y).const_mul (residual k y))
    simpa only [integral_zero,revConv] using z
  simpa only [add_zero] using (h.add a).congr (f₂ := fun j => revConv k (ρ j) (x j))
    (fun j => (reverse_split k hg (i j) (d.meas j) (b j) (x j)).2.symm)

theorem continuous_prim {f : ℝ → ℝ} (hi : ∀ t, IntegrableOn f (Iio t)) :
    Continuous (prim f) := by
  have h (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((((integrableOn_Iic_iff_integrableOn_Iio).mpr
      (hi (max a b))).mono_set) (fun _ hx => hx.2))
  have e (t : ℝ) : prim f t = (∫ x in (0:ℝ)..t, f x) + prim f 0 := by
    rw [← intervalIntegral.integral_Iio_sub_Iio' (hi t) (hi 0)]
    exact (sub_add_cancel _ _).symm
  rw [show prim f = _ from funext e]
  exact (intervalIntegral.continuous_primitive h 0).add continuous_const

theorem Control.continuous (d : Control ρ r E C) (hg : Integrable (residual k))
    (hc : ∀ᵐ t, ContinuousAt r t) : Continuous (revConv k r) := by
  obtain ⟨m,i,b,_⟩ := d.limit
  rw [show revConv k r = _ from funext fun t => (reverse_split k hg i m b t).2]
  refine (continuous_prim (fun t => i.integrableOn)).add (continuous_iff_continuousAt.mpr ?_)
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖residual k z‖ * C)
    (Eventually.of_forall fun x => hg.aestronglyMeasurable.mul
      (m.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
    (hg.norm.mul_const _) ?_
  filter_upwards [(measurePreserving_add_left volume t).quasiMeasurePreserving.ae hc] with z hz
  exact (hz.tendsto.comp (tendsto_id.add_const z)).const_mul _

/-- Laplace normalization at the endpoint. The negative ray vanishes
and the positive ray sees the full limiting mass. No differentiability
of the Helly limit or moment of the kernel error is needed. -/
theorem Control.mass (d : Control ρ r E C) (hg : Integrable (residual k))
    {α q M : ℝ} {Q ε : ℕ → ℝ} (ha : 0 < α) (hq : 0 < q)
    (hQ : Tendsto Q atTop (𝓝 q)) (he : ∀ i, 0 < ε i) (hz : Tendsto ε atTop (𝓝 0))
    (nn : ∀ t, 0 ≤ r t) {B : ℕ → ℝ → ℝ} (eq : ∀ i, B i = revConv k (ρ i))
    (mb : ∀ i, Measurable (B i)) (pm : 0 ≤ M)
    (bound : ∀ i t, ‖exp (-ε i*t) * B i t ^ Q i‖ ≤
      M * exp (α * min t 0 - ε i * max t 0))
    (norm : ∀ i, ε i * (∫ t, exp (-ε i*t) * B i t ^ Q i) = 1) :
    (∫ t, r t) = 1 := by
  let m := ∫ t, r t
  let F (i : ℕ) (x : ℝ) := exp (-x) * B i ((ε i)⁻¹*x) ^ Q i
  have z : Tendsto (fun i => (ε i)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall he⟩ :
      Tendsto ε atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  have e (i : ℕ) (x : ℝ) : -ε i * ((ε i)⁻¹*x) = -x := by
    rw [neg_mul,mul_inv_cancel_left₀ (he i).ne']
  have w (i : ℕ) : (∫ x, F i x) = 1 := by
    have u := Measure.integral_comp_inv_mul_left
      (fun t => exp (-ε i*t) * B i t ^ Q i) (ε i)
    simp only [e, abs_of_pos (he i),smul_eq_mul,norm i] at u
    exact u
  have dom : Integrable (fun x : ℝ => M * exp (-|x|)) := by
    have l : IntegrableOn (fun x => exp (-|x|)) (Iic 0) := by
      refine (integrableOn_exp_Iic 0).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      rw [abs_of_nonpos (mem_Iic.mp ht),neg_neg]
    have u : IntegrableOn (fun x => exp (-|x|)) (Ioi 0) := by
      refine (integrableOn_exp_neg_Ioi 0).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [abs_of_pos (mem_Ioi.mp ht)]
    exact (show Integrable (fun x => exp (-|x|)) by
      simpa only [Iic_union_Ioi,integrableOn_univ] using l.union u).const_mul _
  have b (i : ℕ) (hi : ε i ≤ α) (x : ℝ) : ‖F i x‖ ≤ M * exp (-|x|) := by
    have h := bound i ((ε i)⁻¹*x)
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) pm)
    rcases le_total x 0 with a | a
    · have s := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (he i).le) a
      rw [min_eq_left s,max_eq_right s,mul_zero,sub_zero,abs_of_nonpos a,neg_neg]
      exact (mul_le_mul_of_nonpos_right hi s).trans_eq (mul_inv_cancel_left₀ (he i).ne' _)
    · have s := mul_nonneg (inv_nonneg.mpr (he i).le) a
      rw [min_eq_right s,max_eq_left s,mul_zero,zero_sub,← neg_mul,e,abs_of_nonneg a]
  have lim : Tendsto (fun i => ∫ x, F i x) atTop
      (𝓝 (∫ x, (Ioi (0:ℝ)).indicator (fun t => exp (-t) * m ^ q) x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun i =>
      (show Measurable (F i) by unfold F; have := mb i; fun_prop).aestronglyMeasurable)
      ((hz.eventually (ge_mem_nhds ha)).mono fun i hi => ae_of_all _ (b i hi)) dom ?_
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · rw [indicator_of_notMem (mt mem_Ioi.mp hx.not_gt)]
      have j := z.atTop_mul_const_of_neg hx
      have a : Tendsto (fun i => M * exp (α * ((ε i)⁻¹*x))) atTop (𝓝 0) := by
        simpa only [mul_zero,Function.comp_apply] using
          (Real.tendsto_exp_atBot.comp (j.const_mul_atBot ha)).const_mul M
      refine squeeze_zero_norm (fun i => ?_) a
      have h := bound i ((ε i)⁻¹*x)
      have s := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (he i).le) hx.le
      rw [e,min_eq_left s,max_eq_right s,mul_zero,sub_zero] at h
      exact h
    · rw [indicator_of_mem (mem_Ioi.mpr hx)]
      have a : Tendsto (fun i => B i ((ε i)⁻¹*x)) atTop (𝓝 m) := by
        simp_rw [eq]
        exact d.far hg (z.atTop_mul_const hx)
      exact (a.rpow hQ (.inr hq)).const_mul _
  simp only [w,integral_indicator measurableSet_Ioi,integral_mul_const,
    integral_exp_neg_Ioi_zero,one_mul] at lim
  apply (Real.rpow_left_inj (integral_nonneg nn) zero_le_one hq.ne').mp
  rw [one_rpow]
  exact tendsto_nhds_unique lim tendsto_const_nhds

end Limits

section Normalization
variable {k S : ℝ → ℝ} {α M ε : ℝ}

/-- Subtract the value at the origin *before* passing to a limit. -/
theorem origin_subtraction (hg : Integrable (residual k)) (ms : Measurable S)
    (bs : ∀ t, ‖S t‖ ≤ M) (he : 0 < ε) (norm : ε * (∫ t, S t) = 1) (t : ℝ) :
    (ε * conv k S t - 1) / ε = -prim S t + conv (residual k) S t := by
  have hi := Integrable.of_integral_ne_zero (show (∫ t, S t) ≠ 0 by
    intro h; rw [h,mul_zero] at norm; exact zero_ne_one norm)
  let f := (Ioi t).indicator S
  have fi : Integrable f := hi.indicator measurableSet_Ioi
  have e : (fun z => k z * S (t-z)) =
      fun z => f (t-z) + residual k z * S (t-z) := by
    funext z
    simp only [f,indicator,mem_Ioi,show t < t-z ↔ z < 0 by constructor <;> intro h <;> linarith,
      LeftEdge.residual]
    split <;> ring
  have gi : Integrable (fun z => residual k z * S (t-z)) :=
    hg.mul_bdd (ms.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => bs _)
  have a : prim S t + (∫ x, f x) = ∫ x, S x := by
    rw [prim,← integral_Iic_eq_integral_Iio,show (∫ x, f x) = _ from
      integral_indicator measurableSet_Ioi,← setIntegral_union (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hi.integrableOn hi.integrableOn,Iic_union_Ioi,setIntegral_univ]
  unfold conv
  rw [e, integral_add (fi.comp_sub_left t) gi,integral_sub_left_eq_self,← norm,← a,
    div_eq_iff he.ne']
  ring

theorem prim_cost (ha : 0 < α) (hm : 0 ≤ M) (ms : Measurable S)
    (bs : ∀ t, ‖S t‖ ≤ M * exp (α * min t 0)) (t : ℝ) :
    IntegrableOn S (Iio t) ∧ ‖prim S t‖ ≤ M * (1 / α + |t|) := by
  have b : ∀ x, ‖S x‖ ≤ M * exp (α*x) := fun x => (bs x).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)) hm)
  have i (t) : IntegrableOn S (Iio t) :=
    (((integrableOn_exp_mul_Iic ha t).mono_set Iio_subset_Iic_self).const_mul M).mono'
      ms.aestronglyMeasurable (ae_of_all _ b)
  have a : ‖prim S 0‖ ≤ M * (1/α) := by
    rw [prim,← integral_Iic_eq_integral_Iio]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic ha 0).const_mul M)
      (ae_of_all _ b)).trans_eq ?_
    rw [integral_const_mul,integral_exp_mul_Iic ha,mul_zero,exp_zero]
  have u (x : ℝ) : ‖S x‖ ≤ M :=
    (bs x).trans (mul_le_of_le_one_right hm (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le (min_le_right _ _))))
  have l : ‖prim S t - prim S 0‖ ≤ M * |t| := by
    rw [prim,prim,intervalIntegral.integral_Iio_sub_Iio' (i _) (i _)]
    simpa only [sub_zero,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (fun x _ => u x)
  refine ⟨i t,?_⟩
  rw [mul_add,add_comm]
  exact (norm_le_norm_sub_add (prim S t) (prim S 0)).trans (add_le_add l a)

theorem normalized_cost (hg : Integrable (residual k)) (ha : 0 < α) (hm : 0 ≤ M)
    (ms : Measurable S) (bs : ∀ t, ‖S t‖ ≤ M * exp (α * min t 0))
    (he : 0 < ε) (norm : ε * (∫ t, S t) = 1) (t : ℝ) :
    ‖1 - ε * conv k S t‖ ≤ (M * (1/α + 1 + ∫ z, ‖residual k z‖)) * ε * (1+|t|) := by
  have u (x : ℝ) : ‖S x‖ ≤ M :=
    (bs x).trans (mul_le_of_le_one_right hm (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le (min_le_right _ _))))
  have b : ‖conv (residual k) S t‖ ≤ (∫ z, ‖residual k z‖) * M := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.norm.mul_const M) (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u _) (norm_nonneg _))
  rw [norm_sub_rev,(div_eq_iff he.ne').mp (origin_subtraction hg ms u he norm t),
    norm_mul,Real.norm_of_nonneg he.le,mul_right_comm _ ε (1+|t|)]
  apply mul_le_mul_of_nonneg_right _ he.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (prim_cost ha hm ms bs t).2 b).trans ?_
  have p : 0 ≤ ∫ z, ‖residual k z‖ := integral_nonneg (fun _ => norm_nonneg _)
  have q := one_div_pos.mpr ha
  nlinarith only [mul_nonneg (mul_nonneg hm p) (abs_nonneg t),
    mul_nonneg (mul_nonneg hm q.le) (abs_nonneg t),hm]

theorem log_limit {S : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hg : Integrable (residual k)) (ha : 0 < α) (hm : 0 ≤ M)
    (ms : ∀ i, Measurable (S i)) (bs : ∀ i t, ‖S i t‖ ≤ M * exp (α * min t 0))
    (lim : ∀ t, Tendsto (fun i => S i t) atTop (𝓝 (f t))) (t : ℝ) :
    Tendsto (fun i => -prim (S i) t + conv (residual k) (S i) t)
      atTop (𝓝 (-prim f t + conv (residual k) f t)) := by
  have a : Tendsto (fun i => prim (S i) t) atTop (𝓝 (prim f t)) :=
    tendsto_integral_of_dominated_convergence (fun x => M * exp (α*x))
      (fun i => (ms i).aestronglyMeasurable)
      (((integrableOn_exp_mul_Iic ha t).mono_set Iio_subset_Iic_self).const_mul M)
      (fun i => ae_of_all _ fun x => (bs i x).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)) hm))
      (ae_of_all _ lim)
  have u (j x) : ‖S j x‖ ≤ M :=
    (bs j x).trans (mul_le_of_le_one_right hm (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le (min_le_right _ _))))
  exact a.neg.add (tendsto_integral_of_dominated_convergence (fun z => ‖residual k z‖ * M)
    (fun j => hg.aestronglyMeasurable.mul
      ((ms j).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (hg.norm.mul_const _) (fun j => ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u j _) (norm_nonneg _))
    (ae_of_all _ fun _ => (lim _).const_mul _))

end Normalization

section Bounds

def shape (a d t : ℝ) := exp (a * min t 0 - d * max t 0)

theorem shape_le {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (t : ℝ) :
    shape a d t ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos ha
    (min_le_right _ _)).trans (mul_nonneg hd (le_max_right _ _))))

theorem shape_integrable {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    Integrable (shape a d) := by
  have l : IntegrableOn (shape a d) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp [shape,min_eq_left (mem_Iic.mp ht),max_eq_right (mem_Iic.mp ht)]
  have r : IntegrableOn (shape a d) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [shape,min_eq_right (mem_Ioi.mp ht).le,max_eq_left (mem_Ioi.mp ht).le]
  simpa only [Iic_union_Ioi,integrableOn_univ] using l.union r

theorem shape_tail (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (shape a d) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.mpr hd))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp [shape,min_eq_right ht,max_eq_left ht]

variable {n : ℕ} {α : ℝ}

/-- The series is one plus a nonnegative remainder off the diagonal. -/
theorem kernel_bounds (hp : 0 < α) (ho : α < min 2 (n:ℝ)) {l z : ℝ} (hz : z ≠ 0) :
    let k := seriesLag n α l 0
    exp (-l * max z 0) ≤ k z ∧
      k z ≤ exp (-l * max z 0) * (1 + ‖residual k z‖ + ‖residual k (-z)‖) := by
  intro k
  let J := Riesz.omegaSer n α (exp (-|z|)) 1
  have h : 1 ≤ J := by
    have a : exp (-|z|) ∈ Ioo (0:ℝ) 1 :=
      ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))⟩
    unfold J Riesz.omegaSer
    rw [one_rpow,one_mul]
    have e := (Riesz.series_summable hp ho.le a).le_tsum 0
      (fun j _ => mul_nonneg (Riesz.a_mem hp ho.le j).1 (by positivity))
    simpa [Riesz.term] using e
  have e : k z = exp (-l * max z 0) * J := by
    simp [k,seriesLag,cylG0,hz,J]
  rw [e]
  refine ⟨le_mul_of_one_le_right (exp_pos _).le h,
    mul_le_mul_of_nonneg_left ?_ (exp_pos _).le⟩
  rcases lt_or_gt_of_ne hz with a | a
  · have r : residual k z = J - 1 := by
      rw [LeftEdge.residual,ite_eq_left a,e,max_eq_right a.le,mul_zero,exp_zero,one_mul]
    rw [r]
    linarith [norm_nonneg (residual k (-z)),le_abs_self (J-1), Real.norm_eq_abs (J-1)]
  · have r : residual k (-z) = J - 1 := by
      simp [LeftEdge.residual,k,seriesLag,cylG0,hz,neg_lt_zero.mpr a,
        max_eq_right (neg_nonpos.mpr a.le),J]
    rw [r]
    linarith [norm_nonneg (residual k z),le_abs_self (J-1),Real.norm_eq_abs (J-1)]

/-- The potential is uniformly comparable with exp(λ min(t,0)).
The lower constant is exactly a core mass. -/
theorem potential_bounds (hp : 0 < α) (ho : α < min 2 (n:ℝ))
    {C δ : ℝ} (pc : 0 < C) (pd : 0 < δ) {r : ℝ → ℝ}
    (mr : Measurable r) (pr : ∀ t, 0 ≤ r t) (br : ∀ t, r t ≤ C * shape n δ t)
    (t : ℝ) :
    let l := (n:ℝ)-α
    let k := seriesLag n α l 0
    let g := LeftEdge.residual k
    let Z := revConv k r t / exp (l * min t 0)
    prim r 0 ≤ Z ∧ Z ≤ (∫ x, C * shape α δ x) +
      (∫ z, C * ‖g z‖) + (∫ z, C * ‖g (-z)‖) := by
  intro l k g Z
  have pl : 0 < l := sub_pos.mpr (lt_min_iff.mp ho).2
  have pn := hp.trans (lt_min_iff.mp ho).2
  have ig : Integrable g := (series_error hp ho pl).1
  have b (x) : ‖r x‖ ≤ C * shape n δ x := by
    rw [Real.norm_of_nonneg (pr x)]; exact br x
  have u (x) : ‖r x‖ ≤ C :=
    (b x).trans (mul_le_of_le_one_right pc.le (shape_le pn.le pd.le _))
  have ir := ((shape_integrable pn pd).const_mul C).mono' mr.aestronglyMeasurable (ae_of_all _ b)
  have ik := (reverse_split k ig ir mr u t).1
  let F (x : ℝ) := C * shape α δ x
  let L (z : ℝ) := exp (l * min t 0) * (Iio (0:ℝ)).indicator r (t+z)
  let U (z : ℝ) := exp (l * min t 0) * (F (t+z) + C * ‖g z‖ + C * ‖g (-z)‖)
  have il : Integrable L := ((ir.indicator measurableSet_Iio).comp_add_left t).const_mul _
  have iF : Integrable F := (shape_integrable hp pd).const_mul _
  have iu : Integrable U := (((iF.comp_add_left t).add (ig.norm.const_mul C)).add
    (ig.comp_neg.norm.const_mul C)).const_mul _
  have a : ∀ᵐ z, L z ≤ k z * r (t+z) ∧ k z * r (t+z) ≤ U z := by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    obtain ⟨lo,hi⟩ := kernel_bounds (l := l) hp ho hz
    constructor
    · unfold L
      rw [indicator_apply]
      split
      · rename_i h
        have w : t+z < 0 := h
        refine mul_le_mul_of_nonneg_right (le_trans (exp_le_exp.mpr ?_) lo) (pr _)
        rw [neg_mul,← mul_neg]
        exact mul_le_mul_of_nonneg_left (by grind) pl.le
      · rw [mul_zero]
        exact mul_nonneg ((exp_pos _).le.trans lo) (pr _)
    · have sh : exp (-l * max z 0) * r (t+z) ≤ exp (l * min t 0) * F (t+z) := by
        refine (mul_le_mul_of_nonneg_left (br _) (exp_pos _).le).trans ?_
        unfold F shape
        rw [← mul_assoc,mul_comm _ C,mul_assoc,← exp_add,← mul_assoc,
          mul_comm _ C,mul_assoc,← exp_add]
        apply mul_le_mul_of_nonneg_left _ pc.le
        rw [exp_le_exp]
        have w : min (t+z) 0 - max z 0 ≤ min t 0 := by grind
        unfold l at *
        nlinarith only [mul_le_mul_of_nonneg_left w pl.le]
      have fh : F (t+z) ≤ C := mul_le_of_le_one_right pc.le (shape_le hp.le pd.le _)
      refine (mul_le_mul_of_nonneg_right hi (pr _)).trans ?_
      rw [mul_right_comm]
      apply (mul_le_mul_of_nonneg_right sh (by positivity)).trans
      unfold U
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      change F (t+z) * (1 + ‖g z‖ + ‖g (-z)‖) ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right fh (norm_nonneg (g z)),
        mul_le_mul_of_nonneg_right fh (norm_nonneg (g (-z)))]
  have left := integral_mono_ae il ik (a.mono fun _ h => h.1)
  have right := integral_mono_ae ik iu (a.mono fun _ h => h.2)
  unfold L at left
  unfold U at right
  rw [integral_const_mul,integral_add_left_eq_self,integral_indicator measurableSet_Iio,
    mul_comm] at left
  rw [integral_const_mul,integral_add (f := fun x => F (t+x) + C * ‖g x‖) ((iF.comp_add_left t).add (ig.norm.const_mul C))
    (ig.comp_neg.norm.const_mul C),integral_add (iF.comp_add_left t) (ig.norm.const_mul C),
    integral_add_left_eq_self,mul_comm] at right
  exact ⟨(le_div_iff₀ (exp_pos _)).mpr left, (div_le_iff₀ (exp_pos _)).mpr right⟩

end Bounds


/-- Normalized radial equations with the surface area absorbed in R.
No limits of fields, marginal charts or operator convergence are data. -/
structure Shells (n : ℕ) (α q ω : ℝ) where
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  hq : 0 < q
  hω : 0 < ω
  crit : ((n:ℝ)-α)*(q+1) = (n:ℝ)
  P : ℕ → ℝ
  Q : ℕ → ℝ
  ε : ℕ → ℝ
  w : ℕ → ℝ → ℝ
  B : ℕ → ℝ → ℝ
  pp : ∀ i, 0 < P i
  pq : ∀ i, 0 < Q i
  pe : ∀ i, 0 < ε i
  pw : ∀ i t, 0 < w i t
  upper : ∀ i t, w i t ≤ 1
  anti : ∀ i, Antitone (w i)
  mw : ∀ i, Measurable (w i)
  mb : ∀ i, Measurable (B i)
  relation : ∀ i, ((n:ℝ)-α)*Q i - ε i = α
  zero : Tendsto ε atTop (𝓝 0)
  limitQ : Tendsto Q atTop (𝓝 q)
  scale : Tendsto (fun j => P j * ε j) atTop (𝓝 ((n:ℝ)*(q+1)))
  potential : ∀ j, B j = revConv (seriesLag n α ((n:ℝ)-α) 0)
    (fun t => exp ((n:ℝ)*t) * (ω * w j t ^ P j))
  origin : ∀ j, ε j * (∫ t, exp (-ε j*t) * B j t ^ Q j) = 1
  equation : ∀ j t, w j t = ε j * conv (seriesLag n α ((n:ℝ)-α) 0)
    (fun s => exp (-ε j*s) * B j s ^ Q j) t

namespace Shells
variable {n : ℕ} {α q ω : ℝ} (d : Shells n α q ω)

def R (j : ℕ) (t : ℝ) := exp ((n:ℝ)*t) * (ω * d.w j t ^ d.P j)
def S (j : ℕ) (t : ℝ) := exp (-d.ε j*t) * d.B j t ^ d.Q j
def Z (j : ℕ) (t : ℝ) := d.B j t / exp (((n:ℝ)-α)*min t 0)
def A (j : ℕ) (t : ℝ) := √(d.R j t / d.w j t)
def b (j : ℕ) (t : ℝ) := exp (-d.ε j / 2 * t) * d.B j t ^ ((d.Q j-1)/2)

/-- The exact estimate needed on the source before Helly extraction. -/
def Tail (C δ : ℝ) : Prop := ∀ j t, d.R j t / d.w j t ≤ C * shape n δ t

include d in
theorem pn : 0 < (n:ℝ) := d.hp.trans (lt_min_iff.mp d.ho).2
include d in
theorem pl : 0 < (n:ℝ)-α := sub_pos.mpr (lt_min_iff.mp d.ho).2
include d in
theorem err : Integrable (residual (seriesLag n α ((n:ℝ)-α) 0)) :=
  (series_error d.hp d.ho d.pl).1

theorem pr (j t) : 0 < d.R j t :=
  mul_pos (exp_pos _) (mul_pos d.hω (rpow_pos_of_pos (d.pw _ _) _))

theorem mr (j) : Measurable (d.R j) := by
  have := d.mw j
  unfold R
  fun_prop

theorem ms (j) : Measurable (d.S j) := by
  have := d.mb j
  unfold S
  fun_prop

variable {d} {C δ : ℝ}

theorem Tail.bound (h : d.Tail C δ) (j t) : d.R j t ≤ C * shape n δ t :=
  (le_div_self (d.pr _ _).le (d.pw j t) (d.upper j t)).trans (h j t)

theorem Tail.int (h : d.Tail C δ) (pd : 0 < δ) (j) : Integrable (d.R j) :=
  ((shape_integrable d.pn pd).const_mul C).mono' (d.mr j).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (d.pr _ _).le]; exact h.bound _ _)

theorem Tail.potential (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) :
    ∃ M ≥ 1, ∀ j t, 0 < prim (d.R j) 0 ∧ prim (d.R j) 0 ≤ d.Z j t ∧ d.Z j t ≤ M := by
  let g := LeftEdge.residual (seriesLag n α ((n:ℝ)-α) 0)
  let c := (∫ x, C * shape α δ x) + (∫ z, C * ‖g z‖) + (∫ z, C * ‖g (-z)‖)
  refine ⟨max c 1,le_max_right _ _,fun j t => ⟨?_,?_⟩⟩
  · exact Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp) (h.int pd j).integrableOn
      (ae_of_all _ (d.pr j))
  · obtain ⟨l,r⟩ := potential_bounds d.hp d.ho pc pd (d.mr j) (fun t => (d.pr j t).le)
      (h.bound j) t
    unfold Z
    rw [d.potential]
    exact ⟨l,r.trans (le_max_left _ _)⟩

theorem Tail.scaled (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) :
    ∃ M > 0, ∀ j t, ‖d.S j t‖ ≤ M * shape α (d.ε j) t := by
  obtain ⟨U,hU,z⟩ := h.potential pc pd
  obtain ⟨H,hH⟩ := d.limitQ.bddAbove_range
  refine ⟨U^H,rpow_pos_of_pos (by linarith) _,fun j t => ?_⟩
  have p := (z j t).1.trans_le (z j t).2.1
  have b := (rpow_le_rpow p.le (z j t).2.2 (d.pq j).le).trans
    (Real.rpow_le_rpow_of_exponent_le hU (show d.Q j ≤ H from hH (mem_range_self j)))
  have e : d.S j t = d.Z j t ^ d.Q j * shape α (d.ε j) t := by
    have hB : d.B j t = d.Z j t * exp (((n:ℝ)-α)*min t 0) :=
      (div_mul_cancel₀ _ (exp_pos _).ne').symm
    rw [S,hB,Real.mul_rpow p.le (exp_pos _).le,← exp_mul,mul_left_comm,← exp_add,shape]
    congr 2
    have a := d.relation j
    rcases le_total t 0 with u|u
    · rw [min_eq_left u,max_eq_right u]
      linear_combination t*a
    · rw [min_eq_right u,max_eq_left u]
      ring
  rw [e,shape,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg p.le _) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right b (exp_pos _).le

theorem Tail.origin (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) :
    ∃ M ≥ 0, ∀ j t, ‖1-d.w j t‖ ≤ M * d.ε j * (1+|t|) := by
  obtain ⟨U,p,b⟩ := h.scaled pc pd
  refine ⟨U * (1/α + 1 + ∫ z, ‖residual (seriesLag n α ((n:ℝ)-α) 0) z‖),
    mul_nonneg p.le (add_nonneg (add_nonneg (one_div_nonneg.mpr d.hp.le) zero_le_one)
      (integral_nonneg fun _ => norm_nonneg _)),fun j t => ?_⟩
  rw [d.equation j t]
  refine normalized_cost d.err d.hp p.le (d.ms j) (fun x => (b j x).trans ?_)
    (d.pe j) (d.origin j) t
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _
    (mul_nonneg (d.pe j).le (le_max_right _ _)))) p.le

end Shells

namespace Shells
variable {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω}

/-- A single extraction controls all log radii, including possible
discontinuities of a monotone pointwise limit. -/
structure Selection (d : Shells n α q ω) (C δ : ℝ) where
  tail : d.Tail C δ
  pc : 0 < C
  pd : 0 < δ
  φ : ℕ → ℕ
  strict : StrictMono φ
  f : ℝ → ℝ
  anti : Antitone f
  range : ∀ t, f t ∈ Icc (0:ℝ) 1
  lim : ∀ t, Tendsto (fun j => d.w (φ j) t ^ d.P (φ j)) atTop (𝓝 (f t))

theorem select (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) :
    Nonempty (Selection d C δ) := by
  obtain ⟨φ,f,l,a,r,b⟩ := helly d.pw d.upper d.anti d.pp
  exact ⟨⟨h,pc,pd,φ,l,f,a,r,b⟩⟩

namespace Selection
variable (s : Selection d C δ)

def W (t : ℝ) := ω * s.f t
def ρ (t : ℝ) := exp ((n:ℝ)*t) * s.W t
def B := revConv (seriesLag n α ((n:ℝ)-α) 0) s.ρ
def Φ (t : ℝ) := (n:ℝ)*(q+1)*(-prim (fun x => s.B x ^ q) t +
  conv (LeftEdge.residual (seriesLag n α ((n:ℝ)-α) 0)) (fun x => s.B x ^ q) t)

theorem ctrl : Control (fun j => d.R (s.φ j)) s.ρ (fun t => C * shape n δ t) C where
  meas j := d.mr _
  point t := ((s.lim t).const_mul ω).const_mul _
  major j t := by rw [Real.norm_of_nonneg (d.pr _ _).le]; exact s.tail.bound _ _
  integ := (shape_integrable d.pn s.pd).const_mul _
  bounded t := mul_le_of_le_one_right s.pc.le (shape_le d.pn.le s.pd.le t)
  tail := by simpa only [mul_zero] using (shape_tail n s.pd).const_mul C

theorem contB : Continuous s.B := by
  apply s.ctrl.continuous d.err
  have a : ∀ᵐ t, ContinuousAt s.f t :=
    ae_iff.mpr (s.anti.countable_not_continuousAt.measure_zero _)
  filter_upwards [a] with t ht
  exact (show ContinuousAt (fun x => exp ((n:ℝ)*x)) t by fun_prop).mul
    (continuousAt_const.mul ht)

theorem limB (t : ℝ) :
    Tendsto (fun j => d.B (s.φ j) t) atTop (𝓝 (s.B t)) := by
  simp_rw [d.potential]
  exact s.ctrl.potential d.err t

theorem limS (t : ℝ) :
    Tendsto (fun j => d.S (s.φ j) t) atTop (𝓝 (s.B t ^ q)) := by
  have e : Tendsto (fun j => exp (-d.ε (s.φ j)*t)) atTop (𝓝 1) := by
    simpa only [Function.comp_apply,neg_zero,zero_mul,exp_zero] using!
      Real.continuous_exp.continuousAt.tendsto.comp
        (((d.zero.comp s.strict.tendsto_atTop).neg).mul_const t)
  simpa only [one_mul,Function.comp_apply] using!
    e.mul ((s.limB t).rpow (d.limitQ.comp s.strict.tendsto_atTop) (.inr d.hq))

theorem mass : (∫ t, s.ρ t) = 1 := by
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  exact s.ctrl.mass (α := α) (B := fun j => d.B (s.φ j)) d.err d.hp d.hq
    (d.limitQ.comp s.strict.tendsto_atTop) (fun i => d.pe (s.φ i))
    (d.zero.comp s.strict.tendsto_atTop)
    (fun t => mul_nonneg (exp_pos _).le (mul_nonneg d.hω.le (s.range t).1))
    (fun j => d.potential _) (fun j => d.mb _) p.le
    (fun i => b (s.φ i)) (fun i => d.origin (s.φ i))

/-- Identification of the positive Helly limit by the repaired log equation. -/
theorem identify (t : ℝ) :
    Tendsto (fun j => d.w (s.φ j) t) atTop (𝓝 1) ∧ s.f t = exp (s.Φ t) := by
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  have u (j x) : ‖d.S j x‖ ≤ M * exp (α * min x 0) :=
    (b j x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self _
      (mul_nonneg (d.pe j).le (le_max_right _ _)))) p.le)
  have l := log_limit d.err d.hp p.le (fun j => d.ms (s.φ j))
    (fun j => u (s.φ j)) s.limS t
  have a := power_limit (w := fun i => d.w (s.φ i) t) (P := d.P ∘ s.φ)
    (fun _ => d.pw _ _) (fun i => d.pe (s.φ i)) (d.zero.comp s.strict.tendsto_atTop)
    (d.scale.comp s.strict.tendsto_atTop) (l.congr fun i => by
      rw [d.equation (s.φ i) t]
      exact (origin_subtraction d.err (d.ms (s.φ i))
        (fun x => (b _ x).trans (mul_le_of_le_one_right p.le
          (shape_le d.hp.le (d.pe _).le x))) (d.pe _) (d.origin _) t).symm)
  exact ⟨a.1,tendsto_nhds_unique (s.lim t) a.2⟩

theorem pos (t : ℝ) : 0 < s.f t := (s.identify t).2.symm ▸ exp_pos _

theorem posR (t : ℝ) : 0 < s.ρ t :=
  mul_pos (exp_pos _) (mul_pos d.hω (s.pos t))

theorem cont : Continuous s.f := by
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  have a (t) : ‖s.B t ^ q‖ ≤ M * exp (α * min t 0) :=
    le_of_tendsto (s.limS t).norm (Eventually.of_forall fun j =>
      (b _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg (d.pe _).le (le_max_right _ _)))) p.le))
  have u (t) : ‖s.B t ^ q‖ ≤ M := (a t).trans (mul_le_of_le_one_right p.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.hp.le (min_le_right _ _))))
  have c : Continuous (fun t => s.B t ^ q) :=
    (Real.continuous_rpow_const d.hq.le).comp s.contB
  rw [show s.f = fun t => exp (s.Φ t) from funext fun t => (s.identify t).2]
  refine Real.continuous_exp.comp (continuous_const.mul (Continuous.add
    (continuous_prim fun t => (prim_cost d.hp p.le c.measurable a t).1).neg ?_))
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖residual (seriesLag n α ((n:ℝ)-α) 0) z‖ * M)
    (Eventually.of_forall fun t => d.err.aestronglyMeasurable.mul
      (c.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u _) (norm_nonneg _))
    (d.err.norm.mul_const _) (ae_of_all _ fun z => ?_)
  exact ((c.tendsto (x-z)).comp (tendsto_id.sub_const z)).const_mul _

end Selection
end Shells

namespace Shells
variable {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω}

/-- Physical normalization data for the finite radial singular values. -/
structure Laws (d : Shells n α q ω) (g : ℕ → ℝ) where
  D : ℕ → Global.RadialData
  m : ℕ → ℝ
  coord : ℕ → Coord
  left : ∀ j, (D j).μ = radial (fun t => d.A j t * d.w j t / m j) (coord j)
  right : ∀ j, (D j).ν = radial (fun t => √(d.ε j) * d.b j t * d.B j t / m j) (coord j)
  mass : ∀ j, 0 < m j
  kernel : ∀ j t s, t ≠ s → (D j).K ((coord j).val t) ((coord j).val s) =
    m j ^ 2 * seriesLag n α ((n:ℝ)-α) 0 (t-s) / (d.w j t * d.B j s)
  morse : ∀ j, d.P j * d.Q j * (D j).second = 1
  value : ∀ j, g j = d.P j * d.Q j * (D j).third

theorem Tail.posB (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) (j t) :
    0 < d.B j t := by
  obtain ⟨_,_,z⟩ := h.potential pc pd
  exact (div_pos_iff_of_pos_right (exp_pos _)).mp ((z j t).1.trans_le (z j t).2.1)

theorem ma (d : Shells n α q ω) (j) : Measurable (d.A j) :=
  ((d.mr j).div (d.mw j)).sqrt

theorem mb' (d : Shells n α q ω) (j) : Measurable (d.b j) := by
  have := d.mb j
  unfold b
  fun_prop

theorem law {g : ℕ → ℝ} (d₀ : Laws d g) (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) (j) :
    ShellLaw (d₀.coord j) (d₀.D j) (seriesLag n α ((n:ℝ)-α) 0) (d.A j) (d.b j) (d.w j) (d.B j)
      (d.ε j) (d₀.m j) :=
  ⟨d₀.mass j,d.pe j,fun t => sqrt_pos.mpr (div_pos (d.pr j t) (d.pw _ _)),
    fun t => mul_pos (exp_pos _) (rpow_pos_of_pos (h.posB pc pd j t) _),
    d.pw j,h.posB pc pd j,d.ma j,d.mb' j,d.mw j,d.mb j,d₀.left j,d₀.right j,d₀.kernel j⟩

namespace Selection
variable (s : Selection d C δ)

/-- The lower ratio is uniform along the whole chosen subsequence. -/
theorem core :
    ∃ a > 0, ∃ M ≥ 1, ∀ i t, d.Z (s.φ i) t ∈ Icc a M := by
  obtain ⟨M,hm,z⟩ := s.tail.potential s.pc s.pd
  have h : Tendsto (fun i => prim (d.R (s.φ i)) 0) atTop (𝓝 (prim s.ρ 0)) :=
    tendsto_integral_of_dominated_convergence _
      (fun j => (s.ctrl.meas j).aestronglyMeasurable) s.ctrl.integ.integrableOn
      (fun j => ae_of_all _ (s.ctrl.major j)) (ae_of_all _ s.ctrl.point)
  have a : 0 < prim s.ρ 0 := Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp)
    s.ctrl.limit.2.1.integrableOn (ae_of_all _ s.posR)
  obtain ⟨L,hL⟩ := (h.inv₀ a.ne').bddAbove_range
  have b (i) : (prim (d.R (s.φ i)) 0)⁻¹ ≤ L := hL (mem_range_self i)
  have p := (inv_pos.mpr (z (s.φ 0) 0).1).trans_le (b 0)
  exact ⟨L⁻¹,inv_pos.mpr p,M,hm,fun i t => ⟨(inv_le_of_inv_le₀ (z _ t).1 (b i)).trans
    (z _ t).2.1,(z _ t).2.2⟩⟩

theorem posB (t : ℝ) : 0 < s.B t := by
  obtain ⟨a,p,_,_,z⟩ := s.core
  have b : a ≤ s.B t / exp (((n:ℝ)-α)*min t 0) :=
    ge_of_tendsto ((s.limB t).div_const _) (Eventually.of_forall fun i => (z i t).1)
  exact (div_pos_iff_of_pos_right (exp_pos _)).mp (p.trans_le b)

theorem limA (t : ℝ) :
    Tendsto (fun j => d.A (s.φ j) t) atTop (𝓝 (√(s.ρ t))) := by
  simpa only [div_one] using!
    ((s.ctrl.point t).div (s.identify t).1 one_ne_zero).sqrt

theorem limb (t : ℝ) :
    Tendsto (fun j => d.b (s.φ j) t) atTop (𝓝 (s.B t ^ ((q-1)/2))) := by
  have e := (((d.zero.comp s.strict.tendsto_atTop).neg.div_const 2).mul_const t)
  have r := (s.limB t).rpow
    (((d.limitQ.comp s.strict.tendsto_atTop).sub_const 1).div_const 2) (.inl (s.posB t).ne')
  simpa only [neg_zero,zero_div,zero_mul,exp_zero,one_mul] using!
    (Real.continuous_exp.continuousAt.tendsto.comp e).mul r

include s in
theorem row_bound (j t) :
    ‖d.A j t‖ ≤ √C * exp (-((n:ℝ)/2) * max (-t) 0 - δ/2 * max t 0) := by
  rw [A,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (Real.sqrt_le_sqrt (s.tail j t)).trans_eq ?_
  rw [Real.sqrt_mul s.pc.le,shape,← Real.exp_half]
  have e : min t 0 = -max (-t) 0 := by grind
  rw [e]
  ring_nf

theorem col_bound :
    ∃ M ≥ 0, ∀ i t, ‖d.b (s.φ i) t‖ ≤ M *
      exp (max ((n:ℝ)/2-α) 0 * max (-t) 0 - d.ε (s.φ i)/2 * max t 0) := by
  obtain ⟨a,pa,H,_,z⟩ := s.core
  have l := ((d.limitQ.sub_const 1).div_const 2)
  obtain ⟨u,hu⟩ := l.bddBelow_range
  obtain ⟨v,hv⟩ := l.bddAbove_range
  let T := (Icc a H) ×ˢ Icc u v
  have sub (i t) : (d.Z (s.φ i) t,(d.Q (s.φ i)-1)/2) ∈ T :=
    ⟨z i t,hu (mem_range_self _),hv (mem_range_self _)⟩
  have c : ContinuousOn (fun x : ℝ × ℝ => x.1 ^ x.2) T := fun x hx =>
    (Real.continuousAt_rpow x (.inl (pa.trans_le hx.1.1).ne')).continuousWithinAt
  obtain ⟨x,hx,m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨_,sub 0 0⟩ c
  refine ⟨x.1 ^ x.2,Real.rpow_nonneg (pa.le.trans hx.1.1) _,fun i t => ?_⟩
  set j := s.φ i
  have p := pa.trans_le (z i t).1
  have eq : d.B j t = d.Z j t * exp (((n:ℝ)-α)*min t 0) :=
    (div_mul_cancel₀ _ (exp_pos _).ne').symm
  rw [b,eq,Real.mul_rpow p.le (exp_pos _).le,← exp_mul,mul_left_comm,
    ← exp_add,Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg p.le _) (exp_pos _).le)]
  apply mul_le_mul (m (sub i t)) (exp_le_exp.mpr ?_) (exp_pos _).le
    (Real.rpow_nonneg (pa.le.trans hx.1.1) _)
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),min_eq_left h]
    apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_right (le_max_left ((n:ℝ)/2-α) 0)
      (neg_nonneg.mpr h)) (le_refl (d.ε j / 2 * 0)))
    apply le_of_eq
    linear_combination (t/2) * d.relation j
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),min_eq_right h]
    exact le_of_eq (by ring)

end Selection
end Shells


namespace Shells.Selection
variable {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω} (s : Selection d C δ)

def μ := radialMeasure n s.W
def η := log_marginal s.B q
def V (r : ℝ) := exp (-((n:ℝ)-α)*log r) * s.B (log r)

theorem prob : IsProbabilityMeasure s.μ := by
  constructor
  unfold μ radialMeasure
  rw [Measure.map_apply measurable_exp MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ x, ENNReal.ofReal (s.ρ x)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal s.ctrl.limit.2.1 (ae_of_all _ fun t => (s.posR t).le),
    s.mass,ENNReal.ofReal_one]

theorem Vpos (r : ℝ) : 0 < s.V r := mul_pos (exp_pos _) (s.posB _)
theorem Vmeas : Measurable s.V :=
  (measurable_exp.comp (measurable_const.mul measurable_log)).mul
    (s.contB.measurable.comp measurable_log)

theorem Vlog (t : ℝ) : s.V (exp t) = exp (-((n:ℝ)-α)*t) * s.B t := by
  rw [V,log_exp]

theorem Vscale : (fun t => exp (((n:ℝ)-α)*t)*s.V (exp t)) = s.B := by
  ext t
  rw [s.Vlog,neg_mul,exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']

theorem Vbound : ∃ M, ∀ t, s.V (exp t) ≤ M := by
  obtain ⟨_,_,M,_,z⟩ := s.core
  refine ⟨M,fun t => ?_⟩
  have a : s.B t / exp (((n:ℝ)-α)*min t 0) ≤ M :=
    le_of_tendsto ((s.limB t).div_const _) (Eventually.of_forall fun i => (z i t).2)
  rw [s.Vlog,neg_mul,exp_neg,← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_left (s.posB t).le (exp_pos _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) d.pl.le))).trans a

private theorem sphere_series {hp : 0 < α} {ho : α ≤ min 2 (n:ℝ)}
    {x z : ℝ} (hne : x ≠ z) :
    sphere (.series n α hp ho) (exp x) (exp z) =
      exp (-((n:ℝ)-α)*z) * seriesLag n α ((n:ℝ)-α) 0 (x-z) := by
  simp only [sphere,Real.exp_lt_exp,seriesLag,Compactness.cylG0,
    ite_eq_right (sub_ne_zero.mpr hne),zero_mul,sub_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h,max_eq_right (sub_nonpos.mpr h.le),mul_zero,exp_zero,one_mul,
      abs_of_neg (sub_neg.mpr h),neg_neg]
    simp only [Global.SphericalMean.value,Riesz.omegaSer,Riesz.term,div_one,Real.one_rpow,one_mul,
      Real.rpow_def_of_pos (exp_pos z),log_exp,exp_sub,mul_comm z]
  · rw [ite_eq_right h.not_gt,max_eq_left (sub_nonneg.mpr h.le),abs_of_pos (sub_pos.mpr h),
      neg_sub x z,← mul_assoc,← exp_add,show -((n:ℝ)-α)*z + -((n:ℝ)-α)*(x-z) =
        x * -((n:ℝ)-α) by ring]
    simp only [Global.SphericalMean.value,Riesz.omegaSer,Riesz.term,div_one,Real.one_rpow,one_mul,
      Real.rpow_def_of_pos (exp_pos x),log_exp,exp_sub]

theorem Vpotential (r : ℝ) (pr : 0 < r) :
    Integrable (fun y => sphere (.series n α d.hp d.ho.le) y r) s.μ ∧
    (∫ y, sphere (.series n α d.hp d.ho.le) y r ∂s.μ) = s.V r := by
  obtain ⟨x,rfl⟩ : ∃ x, exp x = r := ⟨log r,exp_log pr⟩
  suffices h : (∫ y, sphere (.series n α d.hp d.ho.le) y (exp x) ∂s.μ) = s.V (exp x) from
    ⟨Integrable.of_integral_ne_zero (h.trans_ne (s.Vpos _).ne'),h⟩
  unfold μ radialMeasure
  rw [(measurable_exp.measurableEmbedding exp_injective).integral_map]
  erw [integral_withDensity_eq_integral_toReal_smul s.ctrl.limit.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),s.Vlog,B,revConv,← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ (-x)]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne x] with y hy
  rw [sphere_series hy,show x + (-x+y) = y by ring,← sub_eq_neg_add,smul_eq_mul,
    ENNReal.toReal_ofReal (s.posR y).le]
  ring

def A₀ (t : ℝ) := √(s.ρ t)
def b₀ (t : ℝ) := s.B t ^ ((q+1)/2)

theorem μeq : s.μ = radial s.A₀ := by
  have a : (fun t => ENNReal.ofReal (s.A₀ t ^ 2)) =
      (fun t => ENNReal.ofReal (s.ρ t)) := by
    ext t
    rw [A₀,Real.sq_sqrt (s.posR t).le]
  rw [radial,a]
  rfl

theorem ηeq : s.η = radial s.b₀ := by
  have a : (fun t => ENNReal.ofReal (s.b₀ t ^ 2)) =
      (fun t => ENNReal.ofReal (s.B t ^ (q+1))) := by
    ext t
    rw [b₀,← rpow_mul_natCast (s.posB t).le, Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]
  rw [radial,a]
  rfl

def X : LogChart s.μ s.A₀ :=
  logChart s.ctrl.limit.1.sqrt (fun t => sqrt_pos.mpr (s.posR t)) s.μeq

def Y : LogChart s.η s.b₀ :=
  logChart (s.contB.measurable.pow_const _) (fun t => rpow_pos_of_pos (s.posB t) _) s.ηeq

def u : Line := s.X.U (@Riesz.unitFn s.μ s.prob)

theorem root : s.u =ᵐ[volume] s.A₀ := by
  let _ := s.prob
  exact s.X.unit s.ctrl.limit.1.sqrt (fun t => sqrt_pos.mpr (s.posR t)) s.μeq

theorem nz : s.u ≠ 0 := by
  have e : ‖s.u‖^2 = 1 := by
    rw [Riesz.sq_norm,← s.mass]
    exact integral_congr_ae (s.root.mono fun t ht => by
      dsimp only
      rw [ht,A₀,Real.sq_sqrt (s.posR t).le])
  intro h
  simp [h] at e

theorem scale :
    Tendsto (fun j => √(d.P (s.φ j) * d.Q (s.φ j) * d.ε (s.φ j))) atTop
      (𝓝 (√((n:ℝ)*(q+1)*q))) := by
  refine (((d.scale.mul d.limitQ).sqrt).comp s.strict.tendsto_atTop).congr fun j => ?_
  simp only [Function.comp_apply,mul_right_comm]

end Shells.Selection

namespace Shells.Selection
variable {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω} (s : Selection d C δ)
  {g : ℕ → ℝ} (L : d.Laws g)

def family : ProjectedFamily s.μ s.η n α where
  toLine := isoCLM s.Y.U
  fromLine := isoCLM s.X.U.symm
  hp := d.hp
  ho := d.ho
  A := d.A ∘ s.φ
  b := d.b ∘ s.φ
  w := d.w ∘ s.φ
  A₀ := s.A₀
  b₀ t := s.B t ^ ((q-1)/2)
  v j := (law L s.tail s.pc s.pd (s.φ j)).vector
  u := s.u
  nz := s.nz
  root j := (law L s.tail s.pc s.pd (s.φ j)).root
  root₀ := s.root
  ma j := d.ma _
  mb j := d.mb' _
  rows := s.limA
  cols := s.limb
  ε := d.ε ∘ s.φ
  eps j := d.pe _
  zero := d.zero.comp s.strict.tendsto_atTop
  decay := by
    obtain ⟨M,pm,b⟩ := s.col_bound
    obtain ⟨H,ph,e⟩ := s.tail.origin s.pc s.pd
    let c := max (max (√C) M) H
    have hc : √C ≤ c := (le_max_left _ _).trans (le_max_left _ _)
    have mc : M ≤ c := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨δ/2,half_pos s.pd,c,ph.trans (le_max_right _ _),fun j t =>
      (s.row_bound (s.φ j) t).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le),
      fun j t => (b j t).trans (mul_le_mul_of_nonneg_right mc (exp_pos _).le),
      fun j t => (e (s.φ j) t).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (d.pe _).le) (by positivity)
  a j := √(d.P (s.φ j) * d.Q (s.φ j) * d.ε (s.φ j))
  c := √((n:ℝ)*(q+1)*q)
  cpos := sqrt_pos.mpr (mul_pos (mul_pos d.pn (add_pos d.hq zero_lt_one)) d.hq)
  scale := s.scale

theorem output : OutputChart (s.family L) s.W := by
  refine ⟨ae_of_all _ fun t => Real.sq_sqrt (s.posR t).le,fun z => ?_⟩
  filter_upwards [s.X.apply (s.X.U.symm z)] with t h
  intro _
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact (mul_comm _ (s.A₀ t)).trans h.symm

theorem input : InputChart (s.family L) s.B q := ⟨ae_of_all _ fun _ => rfl,s.Y.apply⟩

theorem finite (j : ℕ) : FiniteChart ((s.family L).seq j) (g (s.φ j)) := by
  rw [L.value]
  exact (law L s.tail s.pc s.pd (s.φ j)).finite
    ((s.family L).kernels.1 j) (mul_pos (d.pp _) (d.pq _)) (L.morse _) s.Y.U s.X.U

/-- Assemble the endpoint, with both chart identifications and the exact
finite singular values. The sole profile compactness estimate is Tail. -/
def edge : EdgeLimit (g ∘ s.φ) where
  n := n
  α := α
  hp := d.hp
  ho := d.ho
  q := q
  hq := d.hq
  critical := d.crit
  μ := s.μ
  η := s.η
  W := s.W
  source := rfl
  prob := s.prob
  continuous := continuous_const.mul s.cont
  nonnegative t := mul_nonneg d.hω.le (s.range t).1
  decreasing := fun _ _ h => mul_le_mul_of_nonneg_left (s.anti h) d.hω.le
  bounded := ⟨ω,fun t => mul_le_of_le_one_right d.hω.le (s.range t).2⟩
  V := s.V
  positive t _ := s.Vpos t
  measurable := s.Vmeas
  regular := by simp_rw [s.Vlog]; exact Continuous.mul (by fun_prop) s.contB
  bound := s.Vbound
  potential := s.Vpotential
  density := by rw [s.Vscale]; rfl
  F := s.family L
  output := s.output L
  finiteChart := s.finite L
  input := by rw [s.Vscale]; exact s.input L

end Shells.Selection

/-- A scalar tail estimate and normalized physical rows suffice. -/
theorem extract {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω} {g : ℕ → ℝ}
    (L : d.Laws g) (h : d.Tail C δ) (pc : 0 < C) (pd : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (g ∘ φ)) := by
  obtain ⟨s⟩ := Shells.select h pc pd
  exact ⟨s.φ,s.strict,⟨s.edge L⟩⟩

/-- With local C¹ regularity the derivative and mass balance can also
be obtained by the independent integration-by-parts proof in Track 09. -/
theorem Shells.Selection.derivative {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω}
    (s : d.Selection C δ) (hf : ContDiff ℝ 1 s.f) :
    let g := LeftEdge.residual (seriesLag n α ((n:ℝ)-α) 0)
    (∀ᵐ t, HasDerivAt s.B (s.ρ t + revConv g (deriv s.ρ) t) t) ∧
      (∫ t, s.ρ t) = 1 := by
  intro g
  have dn : Differentiable ℝ s.f := hf.differentiable one_ne_zero
  have cr : ContDiff ℝ 1 s.ρ :=
    (show ContDiff ℝ 1 (fun t => exp ((n:ℝ)*t)) by fun_prop).mul (contDiff_const.mul hf)
  have dr := cr.differentiable one_ne_zero
  have ir := s.ctrl.limit.2.1
  have lr : LocallyIntegrable (deriv s.ρ) volume := (cr.continuous_deriv le_rfl).locallyIntegrable
  have hz : Tendsto s.ρ atBot (𝓝 0) := by
    have z := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot d.pn)
    refine squeeze_zero (fun x => (s.posR x).le) (fun x =>
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d.hω.le (s.range x).2) (exp_pos _).le)
      (by simpa using! z.mul_const ω)
  have dd (t) : deriv s.ρ t = (n:ℝ)*s.ρ t + exp ((n:ℝ)*t) * (ω * deriv s.f t) := by
    have a := (((hasDerivAt_id' t).const_mul (n:ℝ)).exp).fun_mul
      ((dn t).hasDerivAt.const_mul ω)
    unfold ρ W
    rw [a.deriv]
    ring
  have le (t) : deriv s.ρ t ≤ (n:ℝ)*s.ρ t := by
    rw [dd]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos d.hω.le (s.anti.deriv_nonpos)))
  have nn (t) := (s.posR t).le
  have v := variation_of_log_bound d.pn nn ir dr lr hz le
  have gm : Measurable g := (series_error d.hp d.ho d.pl).2
  have e : s.Φ = fun t => log (s.f t) := by
    ext t; rw [(s.identify t).2,log_exp]
  have a (t) := (dn t).hasDerivAt.log (s.pos t).ne'
  have c : Differentiable ℝ s.Φ := by rw [e]; exact fun t => (a t).differentiableAt
  have l (t) : s.ρ t * deriv s.Φ t = deriv s.ρ t - (n:ℝ)*s.ρ t := by
    rw [e,(a t).deriv,dd,add_sub_cancel_left,ρ,W]
    have := s.pos t
    field_simp
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  have h (t) : ‖s.B t ^ q‖ ≤ M * exp (α * min t 0) :=
    le_of_tendsto (s.limS t).norm (Eventually.of_forall fun j =>
      (b _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg (d.pe _).le (le_max_right _ _)))) p.le))
  have hi (t) := (prim_cost d.hp p.le
    ((Real.continuous_rpow_const d.hq.le).comp s.contB).measurable h t).1
  exact ⟨(edge_derivative (B := s.B) d.err gm ir v dr hz
    (split_B _ d.err ir dr v hz)).2.2.1,edge_mass _ d.pn d.hq d.err gm nn ir
      (Hardy.integral_pos_on (s := univ) (by simp) ir.integrableOn
        (ae_of_all _ s.posR) |>.trans_eq setIntegral_univ)
      dr lr hz le c l (show s.B = _ from rfl)
      (fun t => (s.posB t).le) hi (fun t => rfl)⟩


/-! ## The positive first mode and the integrated cut -/
namespace Shells

private theorem prefix_deriv {F : ℝ → ℝ} (hm : Measurable F)
    (hi : ∀ x, IntegrableOn F (Iio x)) (t : ℝ) (hc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ y in Iio x, F y) (F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := F) (a := t) (μ := volume))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  refine (h.add_const (∫ y in Iio t, F y)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_Iio_sub_Iio' (hi x) (hi t), sub_add_cancel]

private theorem suffix_deriv {F : ℝ → ℝ} (hm : Measurable F)
    (hi : ∀ x, IntegrableOn F (Ioi x)) (t : ℝ) (hc : ContinuousAt F t) :
    HasDerivAt (fun x => ∫ y in Ioi x, F y) (-F t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl (f := F) (a := t) (μ := volume))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  refine (h.const_sub (∫ y in Ioi t, F y)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi t) (hi x), sub_sub_cancel]

variable {n : ℕ} {α q ω : ℝ} (d : Shells n α q ω)

def M (i) := prim (d.R i)
def H (i) (t : ℝ) := ∫ s in Ioi t, d.S i s
def D (i) (t : ℝ) := d.M i t + future ((n:ℝ)-α) (d.R i) t

/-- Smooth finite rows and the scalar consequence of the positive cut. -/
structure Cut (d : Shells n α q ω) : Prop where
  pb : ∀ j t, 0 < d.B j t
  cr : ∀ j, Continuous (d.R j)
  cs : ∀ j, Continuous (d.S j)
  cut : ∀ j t, d.ε j * d.M j t * d.H j t ≤
    d.R j t * d.w j t / (n:ℝ) + d.S j t * d.B j t

theorem intM (i t) : IntegrableOn (d.R i) (Iio t) := by
  refine (((integrableOn_exp_mul_Iic d.pn t).mono_set Iio_subset_Iic_self).mul_const ω).mono'
    (d.mr i).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (d.pr _ _).le,R]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d.hω.le
    (rpow_le_one (d.pw i s).le (d.upper i s) (d.pp i).le)) (exp_pos _).le

theorem Mpos (i t) : 0 < d.M i t :=
  Hardy.integral_pos_on (by rw [Real.volume_Iio]; simp) (d.intM i t)
    (ae_of_all _ (d.pr i))

theorem Mmono (i) : Monotone (d.M i) :=
  fun _ _ h => setIntegral_mono_set (d.intM i _) (ae_of_all _ fun t => (d.pr i t).le)
    (Eventually.of_forall (Iio_subset_Iio h))

theorem mode_ratio (i t) : d.R i t ≤ (n:ℝ) * d.M i t := by
  let y := ω * (d.w i t) ^ d.P i
  have h := setIntegral_mono_on
    (((integrableOn_exp_mul_Iic d.pn t).mono_set Iio_subset_Iic_self).mul_const y)
    (d.intM i t) measurableSet_Iio (fun s hs => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (d.pw i t).le (d.anti i (mem_Iio.mp hs).le)
        (d.pp i).le) d.hω.le) (exp_pos _).le)
  rw [integral_mul_const,← integral_Iic_eq_integral_Iio,integral_exp_mul_Iic d.pn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h d.pn.le)
  change exp ((n:ℝ)*t)*y ≤ _
  rw [← mul_assoc (n:ℝ),mul_div_cancel₀ _ d.pn.ne']



theorem MD (i t) : d.M i t ≤ d.D i t :=
  le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
    (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (d.pr _ _).le))

theorem Dpos (i t) : 0 < d.D i t := (d.Mpos _ _).trans_le (d.MD _ _)

theorem intS (i) : Integrable (d.S i) := by
  apply Integrable.of_integral_ne_zero
  intro h
  have e : d.ε i * (∫ t, d.S i t) = 1 := d.origin i
  rw [h,mul_zero] at e
  exact zero_ne_one e

namespace Cut
variable {d} (a : d.Cut)
include a

theorem spos (i t) : 0 < d.S i t :=
  mul_pos (exp_pos _) (rpow_pos_of_pos (a.pb i t) _)

theorem hpos (i t) : 0 < d.H i t :=
  Hardy.integral_pos_on (by rw [Real.volume_Ioi]; simp) (d.intS i).integrableOn
    (ae_of_all _ (a.spos i))

theorem Hanti (i) : Antitone (d.H i) :=
  fun _ _ h => setIntegral_mono_set (d.intS i).integrableOn (ae_of_all _ fun t => (a.spos i t).le)
    (Eventually.of_forall (Ioi_subset_Ioi h))

theorem normH (i t) : d.ε i * d.H i t ≤ 1 :=
  (mul_le_mul_of_nonneg_left (setIntegral_le_integral (d.intS i)
    (ae_of_all _ fun t => (a.spos i t).le)) (d.pe i).le).trans_eq (d.origin i)

theorem first (i t) :
    let l := (n:ℝ)-α
    Integrable (fun z => exp (-l * max z 0) * d.R i (t+z)) ∧
    (∫ z, exp (-l * max z 0) * d.R i (t+z)) = d.D i t ∧
    d.D i t ≤ d.B i t ∧ IntegrableOn (fun s => exp (-l*s)*d.R i s) (Ioi t) := by
  intro l
  let k := seriesLag n α l 0
  let F (z : ℝ) := exp (-l * max z 0) * d.R i (t+z)
  have e : d.B i t = ∫ z, k z * d.R i (t+z) := congrFun (d.potential i) t
  have j := Integrable.of_integral_ne_zero (e.symm.trans_ne (a.pb _ _).ne')
  have p (z : ℝ) : 0 ≤ F z := mul_nonneg (exp_pos _).le (d.pr i _).le
  have m : Measurable F := by
    unfold F
    exact Measurable.mul (by fun_prop) ((d.mr i).comp (by fun_prop))
  have u : ∀ᵐ z, F z ≤ k z * d.R i (t+z) :=
    (volume.ae_ne (0:ℝ)).mono fun _ h =>
      mul_le_mul_of_nonneg_right (kernel_bounds d.hp d.ho h).1 (d.pr i _).le
  have g := j.mono_nonneg m.aestronglyMeasurable (ae_of_all _ p) u
  let R (s : ℝ) := exp (-l*s) * d.R i s
  have f : IntegrableOn R (Ioi t) := by
    refine (g.comp_add_left (-t) |>.const_mul (exp (-l*t))).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have w : 0 ≤ -t+s := by linarith [mem_Ioi.mp hs]
    simp only [F,R,max_eq_left w,add_neg_cancel_left,← mul_assoc,← exp_add]
    ring_nf
  have h : (∫ z, F z) = d.D i t := by
    let X := (Iio t).indicator (d.R i)
    let Y := (Ioi t).indicator R
    have m₁ : Integrable X := (d.intM i t).integrable_indicator measurableSet_Iio
    have m₂ : Integrable Y := f.integrable_indicator measurableSet_Ioi
    have r : F =ᵐ[volume] fun z => X (t+z) + exp (l*t) * Y (t+z) := by
      filter_upwards [volume.ae_ne (0:ℝ)] with z hz
      rcases lt_or_gt_of_ne hz with h|h
      · simp [X,Y,F,max_eq_right h.le,h,h.not_gt]
      · simp [X,Y,F,R,max_eq_left h.le,h,h.not_gt,← mul_assoc,← exp_add]
        ring_nf
        exact Or.inl trivial
    rw [integral_congr_ae r,integral_add (m₁.comp_add_left _) ((m₂.comp_add_left _).const_mul _),
      integral_const_mul,integral_add_left_eq_self,integral_add_left_eq_self]
    unfold X Y
    rw [integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioi]
    rfl
  exact ⟨g,h,h.symm.trans_le ((integral_mono_ae g j u).trans_eq e.symm),f⟩

theorem mder (i t) : HasDerivAt (d.M i) (d.R i t) t :=
  prefix_deriv (d.mr i) (d.intM i) t (a.cr i).continuousAt

theorem hder (i t) : HasDerivAt (d.H i) (-d.S i t) t :=
  suffix_deriv (d.ms i) (fun _ => (d.intS i).integrableOn) t (a.cs i).continuousAt

theorem dder (i t) :
    HasDerivAt (d.D i) (((n:ℝ)-α)*(d.D i t-d.M i t)) t := by
  let l := (n:ℝ)-α
  have b := suffix_deriv (F := fun x => exp (-l*x) * d.R i x)
    (Measurable.mul (by fun_prop) (d.mr _)) (fun x => (a.first i x).2.2.2) t
    (ContinuousAt.mul (by fun_prop) (a.cr _).continuousAt)
  refine ((a.mder i t).add ((((hasDerivAt_id' t).const_mul l).exp).fun_mul b)).congr_deriv ?_
  simp only [l,D,future,neg_mul,exp_neg]
  field_simp
  ring

theorem Dmono (i) : Monotone (d.D i) := by
  apply monotone_of_deriv_nonneg fun t => (a.dder i t).differentiableAt
  intro t
  rw [(a.dder i t).deriv]
  exact mul_nonneg d.pl.le (sub_nonneg.mpr (d.MD _ _))

theorem weighted (i) : Antitone (fun t => exp (-((n:ℝ)-α)*t) * d.D i t) := by
  have e (t : ℝ) := (((hasDerivAt_id' t).const_mul (-((n:ℝ)-α))).exp).fun_mul (a.dder i t)
  apply antitone_of_deriv_nonpos fun t => (e t).differentiableAt
  intro t
  rw [(e t).deriv]
  nlinarith only [mul_pos (mul_pos (exp_pos (-((n:ℝ)-α)*t)) d.pl) (d.Mpos i t)]

theorem compare (i) (t z : ℝ) :
    exp (-((n:ℝ)-α)*max z 0) * d.R i (t+z) ≤ (n:ℝ) * d.D i t := by
  refine (mul_le_mul_of_nonneg_left (d.mode_ratio i _) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ d.pn.le
  refine (mul_le_mul_of_nonneg_left (d.MD _ _) (exp_pos _).le).trans ?_
  rcases le_total z 0 with h|h
  · rw [max_eq_right h,mul_zero,exp_zero,one_mul]
    exact a.Dmono i (by linarith)
  · have b := a.weighted i (show t ≤ t+z by linarith)
    dsimp only at b
    rw [mul_add,exp_add,mul_assoc] at b
    rw [max_eq_left h]
    exact le_of_mul_le_mul_left b (exp_pos _)

end Cut
end Shells

namespace Shells.Cut
variable {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω} (a : d.Cut)
include a

/-- Replace the moment estimate for the symmetric kernel remainder by
a small L¹ tail and one delayed source value. The loss η can be chosen
strictly below the spare exponent in the final power estimate. -/
theorem delayed {η : ℝ} (p : 0 < η) :
    ∃ L > 0, ∃ K ≥ 0, ∀ i t, d.B i t ≤ d.D i t + η * d.D i t + K * d.R i (t-L) := by
  let l := (n:ℝ)-α
  let k := seriesLag n α l 0
  let G (z : ℝ) := ‖residual k z‖ + ‖residual k (-z)‖
  have gi : Integrable G := d.err.norm.add d.err.comp_neg.norm
  have gn (z) : 0 ≤ G z := add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨u,L,pu,ul,cost⟩ := exists_lag_cut gi (div_pos p d.pn)
  let S := {z : ℝ | |z| < u ∨ L < |z|}
  have ms : MeasurableSet S :=
    (measurableSet_lt continuous_abs.measurable measurable_const).union
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have gs := gi.indicator ms
  let A := exp ((n:ℝ)*(2*L))
  refine ⟨L,pu.trans ul,(∫ z, G z)*A,mul_nonneg (integral_nonneg gn) (exp_pos _).le,
    fun i t => ?_⟩
  let F (z : ℝ) := exp (-l*max z 0)*d.R i (t+z)
  have f : Integrable F := (a.first i t).1
  let U (z : ℝ) := F z + S.indicator G z * ((n:ℝ)*d.D i t) + G z * (A * d.R i (t-L))
  have ui : Integrable U :=
    (f.add (gs.mul_const _)).add (gi.mul_const _)
  have eq : d.B i t = ∫ z, k z * d.R i (t+z) := congrFun (d.potential i) t
  have b := Integrable.of_integral_ne_zero (eq.symm.trans_ne (a.pb i t).ne')
  have lt : ∀ᵐ z, k z * d.R i (t+z) ≤ U z := by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    have r : k z * d.R i (t+z) ≤ F z + G z * F z := by
      refine (mul_le_mul_of_nonneg_right (kernel_bounds d.hp d.ho hz).2 (d.pr i _).le).trans_eq ?_
      unfold G F k
      ring
    refine r.trans ?_
    unfold U
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      exact le_add_of_le_of_nonneg
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.compare i t z) (gn z)))
        (mul_nonneg (gn _) (mul_nonneg (exp_pos _).le (d.pr _ _).le))
    · have lz : |z| ≤ L := le_of_not_gt (fun e => h (Or.inr e))
      have low : t-L ≤ t+z := by linarith [(abs_le.mp lz).1]
      have r₁ : F z ≤ d.R i (t+z) :=
        mul_le_of_le_one_left (d.pr _ _).le (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.pl.le) (le_max_right _ _)))
      rw [indicator_of_notMem h,zero_mul,add_zero]
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left (r₁.trans ?_) (gn z))
      unfold R A
      rw [← mul_assoc (exp ((n:ℝ)*(2*L))),← exp_add]
      apply mul_le_mul (exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (d.pw _ _).le (d.anti _ low) (d.pp _).le) d.hω.le)
        (mul_nonneg d.hω.le (rpow_pos_of_pos (d.pw _ _) _).le) (exp_pos _).le
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp lz).2]) d.pn.le
  have gt : (∫ z, F z) = d.D i t := (a.first i t).2.1
  refine eq.trans_le ((integral_mono_ae b ui lt).trans ?_)
  unfold U
  rw [integral_add (f := fun z => F z + S.indicator G z * ((n:ℝ)*d.D i t))
    (f.add (gs.mul_const _)) (gi.mul_const _),integral_add f (gs.mul_const _),gt,
    integral_mul_const,integral_mul_const,integral_indicator ms,← mul_assoc,← mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ d.pn).mp cost) (d.Dpos _ _).le)) le_rfl

theorem ratio : ∃ c ≥ 1, ∀ i t, d.B i t ≤ c * d.D i t := by
  obtain ⟨L,p,K,b,h⟩ := a.delayed zero_lt_one
  refine ⟨2 + K*n,by have := d.pn; nlinarith,fun i t => ?_⟩
  have r := (d.mode_ratio i (t-L)).trans (mul_le_mul_of_nonneg_left
    ((d.Mmono i (show t-L ≤ t by linarith)).trans (d.MD i t)) d.pn.le)
  exact (h i t).trans (by linarith only [mul_le_mul_of_nonneg_left r b])

theorem suffix_lower (i t) :
    exp (-d.ε i*t) * d.D i t ^ d.Q i ≤ d.ε i * d.H i t := by
  have p := d.pe i
  have h := setIntegral_mono_on
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) t).mul_const (d.D i t ^ d.Q i))
    (d.intS i).integrableOn measurableSet_Ioi (fun x hx => mul_le_mul_of_nonneg_left
      (rpow_le_rpow (d.Dpos _ _).le
        ((a.Dmono i (mem_Ioi.mp hx).le).trans (a.first i x).2.2.1)
        (d.pq i).le) (exp_pos _).le)
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr p),neg_div_neg_eq] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h p.le)
  rw [← mul_assoc (d.ε i),mul_div_cancel₀ _ p.ne']

theorem log_upper (i) {t : ℝ} (pt : 0 ≤ t) :
    log (d.D i t) ≤ d.ε i * t / q := by
  have m := (a.suffix_lower i t).trans (a.normH i t)
  rw [Real.rpow_def_of_pos (d.Dpos _ _),← exp_add,exp_le_one_iff] at m
  have l : q ≤ d.Q i := by
    apply le_of_mul_le_mul_left _ d.pl
    nlinarith only [d.relation i,d.crit,d.pe i]
  exact ((le_div_iff₀ (d.pq i)).mpr (by linarith only [m])).trans
    (div_le_div_of_nonneg_left (mul_nonneg (d.pe _).le pt) d.hq l)

end Shells.Cut

namespace Shells.Cut
variable {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω} (a : d.Cut)
include a

theorem compareS :
    ∃ c ≥ 0, ∀ i, d.ε i ≤ ((n:ℝ)-α)/2 → ∀ t z,
      d.S i (t-z) ≤ exp (((n:ℝ)-α)/2 * max z 0) * (c * (d.ε i * d.H i t)) := by
  obtain ⟨c,hc,b⟩ := a.ratio
  obtain ⟨Q,hQ⟩ := d.limitQ.bddAbove_range
  have p : 0 ≤ c := zero_le_one.trans hc
  refine ⟨c^Q,Real.rpow_nonneg p _,fun i e t z => ?_⟩
  have r := (rpow_le_rpow (a.pb i (t-z)).le (b i (t-z)) (d.pq i).le)
  rw [mul_rpow p (d.Dpos _ _).le] at r
  refine (mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hc (hQ (mem_range_self i)))
    (Real.rpow_nonneg (d.Dpos _ _).le _))) (exp_pos (-d.ε i*(t-z))).le).trans ?_
  rw [mul_left_comm,mul_left_comm _ (c^Q)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg p _)
  rcases le_total z 0 with h|h
  · rw [max_eq_right h,mul_zero,exp_zero,one_mul]
    exact (a.suffix_lower i _).trans (mul_le_mul_of_nonneg_left
      (a.Hanti i (by linarith)) (d.pe _).le)
  · rw [max_eq_left h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.suffix_lower i t) (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right e h]))
      (rpow_le_rpow (d.Dpos _ _).le (a.Dmono i (by linarith)) (d.pq i).le)
      (Real.rpow_nonneg (d.Dpos _ _).le _) (exp_pos _).le

theorem near_H :
    ∃ c ≥ 0, ∀ i, d.ε i ≤ ((n:ℝ)-α)/2 → ∀ t,
      d.ε i * d.H i t ≤ d.w i t ∧
      d.w i t ≤ (1 + c * d.ε i) * (d.ε i * d.H i t) := by
  let k := seriesLag n α ((n:ℝ)-α) 0
  let g := LeftEdge.residual k
  let A (z : ℝ) := exp (((n:ℝ)-α)/2 * max z 0)
  have gi : Integrable (fun z => A z * g z) :=
    residual_series_L1 d.hp d.ho (half_lt_self d.pl)
  obtain ⟨c,p,b⟩ := a.compareS
  let C := ∫ z, ‖A z * g z‖
  have pc : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C*c,mul_nonneg pc p,fun i e t => ?_⟩
  let H := d.ε i * d.H i t
  let U (z : ℝ) := g z * d.S i (t-z)
  have pu : ∀ᵐ z, 0 ≤ U z ∧ U z ≤ ‖A z * g z‖ * (c * H) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    have h : 0 ≤ g z := by
      have l := (kernel_bounds (l := (n:ℝ)-α) d.hp d.ho hz).1
      unfold g LeftEdge.residual
      apply sub_nonneg.mpr
      split
      · rename_i hn
        simpa only [max_eq_right hn.le,mul_zero,exp_zero] using l
      · exact (exp_pos _).le.trans l
    refine ⟨mul_nonneg h (a.spos _ _).le,?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ A z from (exp_pos _).le) h),
      mul_comm (A z),mul_assoc]
    exact mul_le_mul_of_nonneg_left (b i e t z) h
  have ui : Integrable U := (gi.norm.mul_const (c*H)).mono_nonneg
    (d.err.aestronglyMeasurable.mul
      ((d.ms i).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (pu.mono fun _ h => h.1) (pu.mono fun _ h => h.2)
  have low : 0 ≤ ∫ z, U z := integral_nonneg_of_ae (pu.mono fun _ h => h.1)
  have hi : (∫ z, U z) ≤ C * (c * H) :=
    (integral_mono_ae ui (gi.norm.mul_const _) (pu.mono fun _ h => h.2)).trans_eq
      (integral_mul_const _ _)
  have rr : d.w i t = d.ε i * (d.H i t + ∫ z, U z) := by
    let f := (Ioi t).indicator (d.S i)
    have fi := (d.intS i).indicator (s := Ioi t) measurableSet_Ioi
    have r : (fun z => k z * d.S i (t-z)) = fun z => f (t-z) + U z := by
      funext z
      simp only [U,f,g,LeftEdge.residual,indicator,mem_Ioi,
        show t < t-z ↔ z < 0 by constructor <;> intro h <;> linarith]
      split <;> ring
    rw [d.equation]
    change d.ε i * (∫ z, k z * d.S i (t-z)) = _
    rw [r,integral_add (fi.comp_sub_left t) ui,integral_sub_left_eq_self,
      show (∫ x, f x) = d.H i t from integral_indicator measurableSet_Ioi]
  rw [rr]
  refine ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right low) (d.pe _).le,?_⟩
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (d.pe i).le).trans_eq
  unfold H
  ring

theorem left_D (i) {t : ℝ} (pt : t ≤ 0) :
    d.D i t ≤ (ω / (n:ℝ) + ω / α + 1) * exp (((n:ℝ)-α)*t) := by
  let l := (n:ℝ)-α
  let f (x : ℝ) := exp (-l*x)*d.R i x
  have p := d.pn
  have h := d.hp
  have b (x) : d.R i x ≤ exp ((n:ℝ)*x)*ω :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right d.hω.le
      (rpow_le_one (d.pw i x).le (d.upper i x) (d.pp i).le)) (exp_pos _).le
  have w : d.M i t ≤ ω / (n:ℝ) * exp (l*t) := by
    have m := integral_mono (d.intM i t)
      (((integrableOn_exp_mul_Iic p t).mono_set Iio_subset_Iic_self).mul_const ω) b
    rw [integral_mul_const,← integral_Iic_eq_integral_Iio (f := fun x => exp ((n:ℝ)*x)),integral_exp_mul_Iic p] at m
    refine m.trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm _ ω]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right (sub_le_self _ h.le) pt)) d.hω.le) p.le
  have g : IntegrableOn f (Ioi t) := (a.first _ _).2.2.2
  have b₀ : (∫ s in Ioi 0, f s) ≤ 1 := by
    have a₀ := Real.log_le_iff_le_exp (d.Dpos i 0) |>.mp (a.log_upper i le_rfl)
    simp only [mul_zero,zero_div,exp_zero,D,future] at a₀
    change d.M i 0 + 1 * (∫ s in Ioi 0, f s) ≤ 1 at a₀
    linarith [d.Mpos i 0]
  have u : (∫ s in Ioi t, f s) ≤ ω / α + 1 := by
    have q : Ioc t 0 ⊆ Ioi t := Ioc_subset_Ioi_self
    have m := integral_mono (g.mono_set q)
      (((integrableOn_exp_mul_Iic h 0).mono_set Ioc_subset_Iic_self).mul_const ω)
      (fun x => (mul_le_mul_of_nonneg_left (b x) (exp_pos (-l*x)).le).trans_eq (by
        rw [← mul_assoc,← exp_add]; unfold l; ring_nf))
    have j := setIntegral_le_integral ((integrableOn_exp_mul_Iic h 0).mul_const ω)
      (ae_of_all _ fun _ => mul_nonneg (exp_pos _).le d.hω.le) (s := Ioc t 0)
    rw [Measure.restrict_restrict_of_subset Ioc_subset_Iic_self,integral_mul_const (μ := volume.restrict (Iic (0:ℝ))),
      integral_exp_mul_Iic h,mul_zero,exp_zero,one_div,inv_mul_eq_div] at j
    rw [← Ioc_union_Ioi_eq_Ioi pt,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (g.mono_set q) ((a.first i 0).2.2.2)]
    exact add_le_add (m.trans j) b₀
  exact (add_le_add w (mul_le_mul_of_nonneg_left u (exp_pos (l*t)).le)).trans_eq (by
    unfold l; ring)

end Shells.Cut

namespace Shells.Cut
variable {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω} (a : d.Cut)
include a

theorem left_S :
    ∃ C > 0, ∀ i, (∫ t in Iic 0, d.S i t) ≤ C := by
  obtain ⟨c,hc,ratio⟩ := a.ratio
  obtain ⟨Q,hQ⟩ := d.limitQ.bddAbove_range
  have ph := d.hp
  have pn := d.pn
  have pw := d.hω
  let A := c * (ω / (n:ℝ) + ω / α + 1)
  have h : 1 ≤ A := one_le_mul_of_one_le_of_one_le hc (le_add_of_nonneg_left (by positivity))
  have p : 0 < A := zero_lt_one.trans_le h
  refine ⟨A^Q * (1/α),by positivity,fun i => ?_⟩
  have b (x) (hx : x ∈ Iic (0:ℝ)) : d.S i x ≤ A^Q * exp (α*x) := by
    have e : d.B i x ≤ A * exp (((n:ℝ)-α)*x) :=
      (ratio i x).trans ((mul_le_mul_of_nonneg_left (a.left_D i hx)
        (zero_le_one.trans hc)).trans_eq (mul_assoc _ _ _).symm)
    refine (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (a.pb _ _).le e (d.pq _).le) (exp_pos (-d.ε i*x)).le).trans ?_
    rw [mul_rpow p.le (exp_pos _).le,← exp_mul,mul_left_comm,← exp_add,
      show -d.ε i*x + ((n:ℝ)-α)*x*d.Q i = α*x by linear_combination x*d.relation i]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h
      (hQ (mem_range_self i))) (exp_pos _).le
  refine (setIntegral_mono_on (d.intS i).integrableOn
    ((integrableOn_exp_mul_Iic ph 0).const_mul (A^Q)) measurableSet_Iic b).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Iic ph,mul_zero,exp_zero]

theorem core (x : ℝ) (hx : x ≤ 0) :
    ∃ C : ℝ, ∀ᶠ i in atTop, C ≤ log (d.M i x) := by
  obtain ⟨U,pu,b⟩ := a.left_S
  obtain ⟨_,_,w⟩ := a.near_H
  obtain ⟨A,hA⟩ := d.scale.bddAbove_range
  refine ⟨log (exp ((n:ℝ)*x) * (ω * exp (-2*U*A)) / n),?_⟩
  have z : Tendsto (fun i => d.ε i * U) atTop (𝓝 0) := by simpa using d.zero.mul_const U
  filter_upwards [d.zero.eventually (ge_mem_nhds (half_pos d.pl)),
    z.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i e s
  have h : 1 - d.ε i * U ≤ d.w i 0 := by
    have u := mul_le_mul_of_nonneg_left (b i) (d.pe i).le
    have v := d.origin i
    change d.ε i * (∫ t, d.S i t) = 1 at v
    rw [← integral_add_compl measurableSet_Iic (d.intS i) (s := Iic (0:ℝ)),
      compl_Iic,mul_add] at v
    have y := (w i e 0).1
    unfold H at y
    linarith only [u,v,y]
  have y := d.pw i 0
  have hl : -2 * (d.ε i * U) ≤ log (d.w i 0) := by
    have l := Real.log_le_sub_one_of_pos (inv_pos.mpr y)
    rw [log_inv] at l
    have k : (d.w i 0)⁻¹ ≤ 1 + 2 * (d.ε i * U) := by
      rw [inv_le_iff_one_le_mul₀ y]
      nlinarith only [mul_nonneg (mul_pos (d.pe i) pu).le (sub_nonneg.mpr s),
        mul_le_mul_of_nonneg_right h (show 0 ≤ 1+2*(d.ε i*U) by have := d.pe i; positivity)]
    linarith
  have y₁ : exp (-2*U*A) ≤ d.w i 0 ^ d.P i := by
    rw [rpow_def_of_pos y,exp_le_exp]
    have z : d.P i * d.ε i ≤ A := hA (mem_range_self i)
    nlinarith only [mul_le_mul_of_nonneg_right hl (d.pp i).le,mul_le_mul_of_nonneg_left z pu.le]
  have xx : exp ((n:ℝ)*x) * (ω * exp (-2*U*A)) / n ≤ d.M i x := by
    · rw [div_le_iff₀ d.pn,mul_comm (d.M i x)]
      exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (y₁.trans (rpow_le_rpow y.le (d.anti i hx) (d.pp i).le)) d.hω.le)
          (exp_pos _).le) (d.mode_ratio i x)
  exact Real.log_le_log (div_pos (mul_pos (exp_pos _) (mul_pos d.hω (exp_pos _))) d.pn) xx

end Shells.Cut

namespace Shells.Cut

private theorem scalar {M N D B R T S w u c K n η : ℝ}
    (p : 0 < M) (b : M ≤ D) (g : D ≤ B) (y : 0 < N) (f : N ≤ D)
    (x : 0 < u) (r : 0 ≤ R) (z : 0 ≤ T) (h : 0 < n)
    (k : 0 ≤ K) (a : 0 ≤ c)
    (cut : u * M ≤ R*w/n + S*B) (e : w ≤ c*u)
    (delay : B ≤ D + η * D + K*T) :
    1 - η - ((D-M)/D + K*(T/N) + (c/n)*(R/M)) ≤ S/u := by
  have pd := p.trans_le b
  have pb := pd.trans_le g
  have p₂ : 0 ≤ K*T := mul_nonneg k z
  have h₁ : (B-M)/B ≤ (D-M)/D + η + K*(T/N) := by
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr (b.trans g)) pd g).trans ?_
    have l₂ : K*T/D ≤ K*(T/N) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left p₂ y f
    refine le_trans ?_ (add_le_add le_rfl l₂)
    rw [show (D-M)/D+η = (D-M+η*D)/D by field_simp,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) pd.le
  have h₂ : R*w/n / (B*u) ≤ c/n*(R/M) := by
    have u₁ := mul_le_mul_of_nonneg_left e r
    have u₂ := div_le_div_of_nonneg_left (mul_nonneg a r) p (b.trans g)
    calc
      _ ≤ R*(c*u)/n/(B*u) := by gcongr
      _ = (c*R/B)/n := by field_simp
      _ ≤ (c*R/M)/n := div_le_div_of_nonneg_right u₂ h.le
      _ = _ := by ring
  have w₁ : 1 - (B-M)/B ≤ R*w/n/(B*u) + S/u := by
    rw [show 1 - (B-M)/B = M/B by field_simp; ring]
    field_simp
    nlinarith only [(le_div_iff₀ h).mp (show u*M - S*B ≤ R*w/n by linarith only [cut])]
  linarith only [w₁,h₁,h₂]

variable {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω} (a : d.Cut)
include a

/-- Integrated form of the cut. For each fixed loss η the same two
constants work at every radius and at all sufficiently late indices. -/
theorem integrated {η : ℝ} (p : 0 < η) :
    ∃ U V : ℝ, ∀ᶠ i in atTop, ∀ t ≥ (0:ℝ),
      log (d.w i t) ≤ d.ε i * (U - (1-η-V*d.ε i)*t) := by
  obtain ⟨L,pL,K,hK,delay⟩ := a.delayed p
  obtain ⟨c,hc,near⟩ := a.near_H
  obtain ⟨h,lower⟩ := a.core (-L) (neg_nonpos.mpr pL.le)
  let l := (n:ℝ)-α
  let b := (1+c)/(n:ℝ)
  let E := 1/l + K + b
  have pl : 0 < l := d.pl
  have pb : 0 ≤ b := div_nonneg (by linarith) d.pn.le
  refine ⟨c-E*h,E/q,?_⟩
  filter_upwards [lower,d.zero.eventually (ge_mem_nhds (half_pos pl)),
    d.zero.eventually (ge_mem_nhds zero_lt_one)] with i low small small'
  let e := d.ε i
  have pe : 0 < e := d.pe i
  let J (t : ℝ) := (1/l)*log (d.D i t) + K*log (d.M i (t-L)) + b*log (d.M i t)
  let Y (t : ℝ) := log (e * d.H i t) + e*((1-η)*t - J t)
  have ep (t) := mul_pos pe (a.hpos i t)
  have jd (t : ℝ) : HasDerivAt J
      ((d.D i t - d.M i t) / d.D i t + K*(d.R i (t-L)/d.M i (t-L)) +
        b*(d.R i t/d.M i t)) t := by
    have e₁ := ((a.dder i t).log (d.Dpos i t).ne').const_mul (1/l)
    have e₂ := (((a.mder i (t-L)).log (d.Mpos i (t-L)).ne').comp t
      ((hasDerivAt_id' t).sub_const L)).const_mul K
    have e₃ := ((a.mder i t).log (d.Mpos i t).ne').const_mul b
    refine ((e₁.add e₂).add e₃).congr_deriv ?_
    simp only [mul_one]
    change 1/l * (l * _ / _) + _ + _ = _
    field_simp
  have yd (t : ℝ) := (((a.hder i t).const_mul e).log (ep t).ne').add
    ((((hasDerivAt_id' t).const_mul (1-η)).sub (jd t)).const_mul e)
  have anti : Antitone Y := by
    apply antitone_of_deriv_nonpos fun t => (yd t).differentiableAt
    intro t
    have cut : (e * d.H i t) * d.M i t ≤ d.R i t * d.w i t / (n:ℝ) +
        d.S i t * d.B i t := by rw [mul_right_comm]; exact a.cut i t
    have eq : d.w i t ≤ (1+c)*(e*d.H i t) :=
      (near i small t).2.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right hc small')) (ep _).le)
    have m := scalar (d.Mpos _ _) (d.MD _ _) (a.first _ _).2.2.1 (d.Mpos i (t-L))
      ((d.Mmono i (sub_le_self t pL.le)).trans (d.MD _ _)) (ep t)
      (d.pr _ _).le (d.pr _ (t-L)).le d.pn hK (by linarith : 0 ≤ 1+c) cut eq (delay i t)
    rw [(yd t).deriv]
    simp only [mul_one,mul_neg,neg_div,mul_div_assoc]
    unfold b
    nlinarith only [mul_le_mul_of_nonneg_left m pe.le]
  have Z : Y 0 ≤ -e*(E*h) := by
    have r : E*h ≤ J 0 := by
      have m := Real.log_le_log (d.Mpos i (-L)) (d.Mmono i (neg_nonpos.mpr pL.le))
      have y := Real.log_le_log (d.Mpos i 0) (d.MD i 0)
      unfold E J
      rw [zero_sub,add_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (low.trans (m.trans y))
        (one_div_nonneg.mpr pl.le)) (mul_le_mul_of_nonneg_left low hK))
          (mul_le_mul_of_nonneg_left (low.trans m) pb)
    have j := log_nonpos (ep 0).le (a.normH i 0)
    unfold Y
    nlinarith only [j,mul_le_mul_of_nonneg_left r pe.le]
  intro t ht
  have bound : J t ≤ E * (e*t/q) := by
    have h₁ := a.log_upper i ht
    have h₂ := (Real.log_le_log (d.Mpos _ _) (d.MD i t)).trans h₁
    have h₃ := (Real.log_le_log (d.Mpos _ _) (d.Mmono i (sub_le_self t pL.le))).trans h₂
    unfold E J
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (one_div_nonneg.mpr pl.le))
      (mul_le_mul_of_nonneg_left h₃ hK)) (mul_le_mul_of_nonneg_left h₂ pb)
  have y := (anti ht).trans Z
  have u := Real.log_le_log (d.pw i t) (near i small t).2
  have pos : 0 < 1 + c*e := by positivity
  rw [Real.log_mul pos.ne' (ep t).ne'] at u
  have v := Real.log_le_sub_one_of_pos pos
  have z := mul_le_mul_of_nonneg_left bound pe.le
  unfold Y at y
  change log (d.w i t) ≤ e * (c-E*h - (1-η-E/q*e)*t)
  simp only [div_eq_mul_inv] at z ⊢
  linarith only [u,v,y,z]

end Shells.Cut

namespace Shells
variable {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω}

/-- The repaired envelope, before taking subsequences. In particular
the density in the raw kernel has a *strictly* integrable right tail. -/
theorem Cut.envelope (a : d.Cut) :
    ∃ C > 0, ∃ δ > 0, ∀ᶠ i in atTop, ∀ t, d.R i t / d.w i t ≤ C * shape n δ t := by
  let p := (n:ℝ)*(q+1)
  let η := q/(2*(q+1))
  let δ := (n:ℝ)*q/4
  have hn := d.pn
  have hq := d.hq
  have pd : 0 < δ := by unfold δ; positivity
  have pp : 0 < p := by unfold p; positivity
  have pm : (n:ℝ) + δ < p*(1-η) := by
    unfold p δ η
    field_simp
    nlinarith [mul_pos hn hq, mul_pos hn (sq_pos_of_pos hq)]
  obtain ⟨U,V,estimate⟩ := a.integrated (η := η) (by unfold η; positivity)
  have h : Tendsto (fun i => (d.P i - 1) * d.ε i) atTop (𝓝 p) := by
    simpa only [sub_zero,sub_mul,one_mul] using d.scale.sub d.zero
  have l : Tendsto (fun i => (d.P i - 1) * d.ε i * (1-η-V*d.ε i))
      atTop (𝓝 (p*(1-η))) := by
    simpa only [mul_zero,sub_zero] using h.mul ((d.zero.const_mul V).const_sub (1-η))
  obtain ⟨A,hA⟩ := (h.mul_const U).bddAbove_range
  let C := max ω (ω * exp A)
  refine ⟨C,d.hω.trans_le (le_max_left _ _),δ,pd,?_⟩
  filter_upwards [estimate,h.eventually (lt_mem_nhds pp),l.eventually (le_mem_nhds pm)]
    with i e v s
  have p₁ : 0 < d.P i - 1 := pos_of_mul_pos_left v (d.pe _).le
  intro t
  have eq : d.R i t / d.w i t = ω * (exp ((n:ℝ)*t) * d.w i t ^ (d.P i - 1)) := by
    rw [R,Real.rpow_sub_one (d.pw i t).ne']
    ring
  rw [eq]
  rcases le_total t 0 with ht|ht
  · rw [shape,min_eq_left ht,max_eq_right ht,mul_zero,sub_zero]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le
      (Real.rpow_le_one (d.pw _ _).le (d.upper i t) p₁.le)) d.hω.le).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  · rw [shape,min_eq_right ht,max_eq_left ht,mul_zero,zero_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
    rw [mul_assoc ω,Real.rpow_def_of_pos (d.pw i t),← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ d.hω.le
    rw [exp_le_exp]
    have y : (d.P i-1)*d.ε i*U ≤ A := hA (mem_range_self i)
    linarith only [mul_le_mul_of_nonneg_right (e t ht) p₁.le,
      mul_le_mul_of_nonneg_right s ht,y]

def subseq (d : Shells n α q ω) (φ : ℕ → ℕ) (p : StrictMono φ) : Shells n α q ω where
  hp := d.hp
  ho := d.ho
  hq := d.hq
  hω := d.hω
  crit := d.crit
  P := d.P ∘ φ
  Q := d.Q ∘ φ
  ε := d.ε ∘ φ
  w := d.w ∘ φ
  B := d.B ∘ φ
  pp i := d.pp (φ i)
  pq i := d.pq (φ i)
  pe i := d.pe (φ i)
  pw i := d.pw (φ i)
  upper i := d.upper (φ i)
  anti i := d.anti (φ i)
  mw i := d.mw (φ i)
  mb i := d.mb (φ i)
  relation i := d.relation (φ i)
  zero := d.zero.comp p.tendsto_atTop
  limitQ := d.limitQ.comp p.tendsto_atTop
  scale := d.scale.comp p.tendsto_atTop
  potential i := d.potential (φ i)
  origin i := d.origin (φ i)
  equation i := d.equation (φ i)

end Shells

namespace Shells
variable {n : ℕ} {α q ω : ℝ} (d : Shells n α q ω)

def u (a : ℝ) (i : ℕ) (t : ℝ) := exp (a*t) * d.w i t
def v (a : ℝ) (i : ℕ) (t : ℝ) := exp (-a*t) * d.B i t

/-- Regularity of the finite cylindrical representatives. -/
structure Regular (d : Shells n α q ω) : Prop where
  profiles : ∀ i, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = (n:ℝ)-α ∧
    a*(d.P i+1) = n ∧ b*(d.Q i+1) = n ∧
    Profile (d.P i) (d.u a i) ∧ Profile (d.Q i) (d.v a i)

private theorem tilt {a b : ℝ} (ab : a+b = (n:ℝ)-α) (z : ℝ) :
    seriesLag n α b a z = exp (a*z)*seriesLag n α ((n:ℝ)-α) 0 z ∧
    seriesLag n α a b (-z) = exp (a*z)*seriesLag n α ((n:ℝ)-α) 0 z := by
  by_cases h : z = 0
  · simp [h,seriesLag,cylG0]
  have r : z = max z 0 - max (-z) 0 := by grind
  simp only [seriesLag,cylG0,ite_eq_right h,ite_eq_right (neg_ne_zero.mpr h),
    neg_neg,abs_neg,zero_mul,sub_zero,← mul_assoc,← exp_add]
  rw [← ab,show a*z + -(a+b)*max z 0 = -b*max z 0 - a*max (-z) 0 by
    linear_combination a*r]
  exact ⟨rfl,by ring_nf⟩

variable {d} {a b : ℝ} {i : ℕ}

theorem left_row (ab : a+b = (n:ℝ)-α) (aeq : a*(d.Q i+1) = d.ε i)
    (pos : ∀ t, 0 < d.B i t) (t : ℝ) :
    d.u a i t = d.ε i/ω * ω * ∫ s, seriesLag n α b a (t-s) * (d.v a i s)^d.Q i := by
  rw [u,d.equation,conv,div_mul_cancel₀ _ d.hω.ne',mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [v,sub_sub_cancel,(tilt ab z).1,Real.mul_rpow (exp_pos _).le (pos _).le,← exp_mul]
  rw [show -d.ε i * (t-z) = a*z + (-a*(t-z)*d.Q i) - a*t by
    linear_combination (t-z)*aeq,exp_sub,exp_add]
  field_simp

theorem right_row (ab : a+b = (n:ℝ)-α) (hP : a*(d.P i+1) = n) (t : ℝ) :
    d.v a i t = ω * ∫ s, seriesLag n α a b (t-s) * (d.u a i s)^d.P i := by
  rw [v,d.potential,revConv,← integral_const_mul,← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [u,show t-(t+z) = -z by ring,(tilt ab z).2,Real.mul_rpow (exp_pos _).le
    (d.pw _ _).le,← exp_mul]
  rw [show (n:ℝ)*(t+z) = a*z + a*(t+z)*d.P i + a*t by linear_combination -(t+z)*hP,
    exp_add,exp_add,neg_mul,exp_neg]
  field_simp

theorem Regular.cut (r : d.Regular) : d.Cut := by
  have p (i t) : 0 < d.B i t := by
    obtain ⟨a,_,_,_,_,_,_,_,hv⟩ := r.profiles i
    exact pos_of_mul_pos_right (hv.pos t) (exp_pos _).le
  have re (i a) (e : a*(d.P i+1) = n) (t : ℝ) :
      d.R i t = ω * (exp (a*t) * d.u a i t ^ d.P i) := by
    rw [R,u,Real.mul_rpow (exp_pos _).le (d.pw _ _).le,← exp_mul,
      ← mul_assoc (exp (a*t)),← exp_add,show a*t+a*t*d.P i = (n:ℝ)*t by
        linear_combination t*e]
    ring
  have se (i a) (e : a*(d.Q i+1) = d.ε i) (t : ℝ) :
      d.S i t = exp (-a*t) * d.v a i t ^ d.Q i := by
    rw [S,v,Real.mul_rpow (exp_pos _).le (p _ _).le,← exp_mul,
      ← mul_assoc (exp (-a*t)),← exp_add,show -a*t+-a*t*d.Q i = -d.ε i*t by
        linear_combination -t*e]
  have eq (i a b) (ab : a+b = (n:ℝ)-α) (e : b*(d.Q i+1) = n) :
      a*(d.Q i+1) = d.ε i := by
    linear_combination (d.Q i+1)*ab - e + d.relation i
  refine ⟨p,fun i => ?_,fun i => ?_,fun i t => ?_⟩
  · obtain ⟨a,_,_,_,_,hP,_,hu,_⟩ := r.profiles i
    rw [show d.R i = _ from funext (re i a hP)]
    exact continuous_const.mul (Continuous.mul (by fun_prop) hu.source.diff.continuous)
  · obtain ⟨a,b,_,_,ab,_,hQ,_,hv⟩ := r.profiles i
    rw [show d.S i = _ from funext (se i a (eq i a b ab hQ))]
    exact Continuous.mul (by fun_prop) hv.source.diff.continuous
  · obtain ⟨a,b,pa,pb,ab,hP,hQ,hu,hv⟩ := r.profiles i
    have e := eq i a b ab hQ
    have cut := cut_of_integral d.hp d.ho pa pb (div_pos (d.pe i) d.hω) d.hω hu hv
      hP hQ (left_row ab e (p i)) (right_row ab hP) t
    have m : d.M i t = ω * ∫ s in Iio t, exp (a*s) * d.u a i s ^ d.P i := by
      unfold M prim
      simp_rw [re i a hP]
      exact integral_const_mul _ _
    have w : d.R i t * d.w i t = ω * d.u a i t ^ (d.P i+1) := by
      rw [re i a hP,Real.rpow_add_one (hu.pos t).ne']
      unfold u
      ring
    have z : d.S i t * d.B i t = d.v a i t ^ (d.Q i+1) := by
      rw [se i a e,Real.rpow_add_one (hv.pos t).ne']
      unfold v
      ring
    have h : d.H i t = ∫ s in Ioi t, exp (-a*s) * d.v a i s ^ d.Q i := by
      unfold H
      simp_rw [se i a e]
    have bb : d.ε i * b = a * (n:ℝ) := by rw [← e,← hQ]; ring
    rw [w,z,m,h]
    have hn := d.pn
    have hw := d.hω
    field_simp at cut ⊢
    rw [bb] at cut
    apply le_of_mul_le_mul_left _ pa
    linarith only [cut]

end Shells

/-- Full normalized edge theorem. No uniform estimates, convergence,
cut inequality or regularity of a limiting object are hypotheses. -/
theorem extraction {n : ℕ} {α q ω : ℝ} {d : Shells n α q ω} {g : ℕ → ℝ}
    (L : d.Laws g) (r : d.Regular) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (g ∘ φ)) := by
  obtain ⟨C,pc,δ,pd,e⟩ := r.cut.envelope
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  let ψ := fun j => j + N
  have m : StrictMono ψ := fun _ _ a => Nat.add_lt_add_right a _
  have l : (d.subseq ψ m).Laws (g ∘ ψ) :=
    ⟨L.D ∘ ψ,L.m ∘ ψ,L.coord ∘ ψ,fun j => L.left (ψ j),fun j => L.right (ψ j),
      fun j => L.mass (ψ j),fun j => L.kernel (ψ j),fun j => L.morse (ψ j),
      fun j => L.value (ψ j)⟩
  have b : (d.subseq ψ m).Tail C δ := fun j => h (ψ j) (Nat.le_add_left _ _)
  obtain ⟨φ,p,z⟩ := extract l b pc pd
  exact ⟨ψ ∘ φ,m.comp p,z⟩

section Interior
variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]

/-- A tracked optimizer in one interior segment. The branch need not
come with any continuity proof or prescribed choice of eigenfunctions. -/
structure Patch (Z : Type*) [TopologicalSpace Z] [T2Space Z]
    (P Q lam : ℝ → ℝ) (c : ℝ) where
  path : Global.Path Z
  anchor : Global.Anchor path
  param : ℝ → Global.Segment
  cont : ContinuousAt param c
  track : ∀ᶠ t in 𝓝 c, P t * Q t = path.pq (param t) ∧
    ∃ x ∈ path.opt (param t), lam t = (path.radial (param t) x).third

variable {P Q lam : ℝ → ℝ} {c : ℝ}

theorem Patch.interior (h : Patch Z P Q lam c) :
    ContinuousAt (fun x => P x * Q x * lam x) c ∧
    ∃ R : Global.RadialData, 0 < P c * Q c ∧ P c * Q c * R.second = 1 ∧ lam c = R.third := by
  let B := h.path
  let s := h.param c
  obtain ⟨eq,y,hy,ey⟩ := h.track.self_of_nhds
  have m := Global.extremizer_morse B s hy
  let a := Global.morse_chart B s ⟨y,m⟩
  have t : Tendsto (fun u => (u,a.branch u)) (𝓝 s)
      (𝓝[Secant.familyGraph B.sol] (s,y)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [a.base,id_eq] using (tendsto_id.prodMk_nhds a.cont.tendsto),
      a.solves.mono fun _ hx => hx.1⟩
  refine ⟨?_,B.radial s y,eq.symm ▸ zero_lt_one.trans (B.hyperbola s),?_,ey⟩
  · have l := ((B.continuity s y m.1).tendsto.comp t).comp h.cont.tendsto
    unfold ContinuousAt
    dsimp only
    rw [show P c * Q c * lam c = B.pq s * (B.radial s y).third by rw [eq,ey]]
    refine l.congr' ?_
    filter_upwards [h.track,h.cont.tendsto.eventually a.solves] with x hx ha
    obtain ⟨e,z,hz,v⟩ := hx
    obtain ⟨w,e₁,e₂,_⟩ := (Global.global_hls_uniqueness B h.anchor (h.param x)).2
    have u : a.branch (h.param x) = z :=
      (mem_singleton_iff.mp (e₁ ▸ ha : a.branch (h.param x) ∈ ({w} : Set Z))).trans
        (mem_singleton_iff.mp (e₂ ▸ hz : z ∈ ({w} : Set Z))).symm
    simp only [Function.comp_apply,u,e,v,B]
  · rw [eq]; exact m.2

/-- Exchange symmetry only needs to hold for the scaled third value.
Right-endpoint data are obtained by reflection before extraction. -/
theorem uniform_gap_of_shells (patch : ∀ c ∈ Ioo (0:ℝ) 1, Nonempty (Patch Z P Q lam c))
    (swap : ∀ c ∈ Ioo (0:ℝ) 1, P (1-c)*Q (1-c)*lam (1-c) = P c*Q c*lam c)
    {n : ℕ} {α q ω : ℝ}
    (left : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioo (0:ℝ) 1) → Tendsto u atTop (𝓝 0) →
      ∃ d : Shells n α q ω, d.Regular ∧
        Nonempty (d.Laws (fun i => P (u i)*Q (u i)*lam (u i)))) :
    sSup ((fun c => P c * Q c * lam c) '' Ioo 0 1) < 1 := by
  refine LeftEdge.uniform_gap P Q lam
    (fun c hc => (patch c hc).some.interior.1.continuousWithinAt)
    (fun c hc => (patch c hc).some.interior.2) ?_
  intro u hu l
  rcases l with l | l
  · obtain ⟨d,h,⟨L⟩⟩ := left u hu l
    exact extraction L h
  · let v := fun i => 1 - u i
    have hv (i) : v i ∈ Ioo (0:ℝ) 1 :=
      ⟨sub_pos.mpr (hu i).2,sub_lt_self _ (hu i).1⟩
    obtain ⟨d,h,⟨L⟩⟩ := left v hv (by simpa only [sub_self] using l.const_sub 1)
    have e : (fun i => P (v i)*Q (v i)*lam (v i)) =
        (fun i => P (u i)*Q (u i)*lam (u i)) := funext fun i => swap (u i) (hu i)
    rw [e] at L
    exact extraction L h

end Interior

/-! ## Quantile bins and the radial prediction inequality -/
open scoped InnerProduct
section Bins
variable {m : ℕ}

/-- Quantiles use the right endpoint convention of the crossing gate.
Flat portions of the distribution function require no strict positivity. -/
structure Bins (m : ℕ) where
  idx : ℝ → Fin (m+1)
  sets : ∀ j, MeasurableSet {t | idx t = j}
  cut : ∀ k : ℕ, 0 < k → k ≤ m → ∃ c, ∀ t, (idx t).val < k ↔ t ≤ c

theorem quantiles (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hμ : 0 < μ.real univ) (m : ℕ) :
    ∃ b : Bins m, ∀ i, μ.real {t | b.idx t = i} = μ.real univ / ((m:ℝ)+1) := by
  classical
  let A := μ.real univ / ((m:ℝ)+1)
  have pa : 0 < A := by unfold A; positivity
  have last : ((m:ℝ)+1)*A = μ.real univ := mul_div_cancel₀ _ (by positivity)
  have choose (k : ℕ) : ∃ c : ℝ, 0 < k → k ≤ m → μ.real (Iic c) = k*A := by
    by_cases h : 0 < k ∧ k ≤ m
    · have l : 0 < (k:ℝ)*A := mul_pos (by exact_mod_cast h.1) pa
      have u : (k:ℝ)*A < μ.real univ := by
        rw [← last]
        exact mul_lt_mul_of_pos_right (lt_add_of_le_of_pos (by exact_mod_cast h.2) zero_lt_one) pa
      obtain ⟨x,hx⟩ := ((MorseCompactness.tendsto_measureReal_Iio_atBot μ).eventually
        (gt_mem_nhds l)).exists
      obtain ⟨y,hy⟩ := ((MorseCompactness.tendsto_measureReal_Iio_atTop μ).eventually
        (lt_mem_nhds u)).exists
      have xy : x ≤ y := le_of_not_gt fun r => (hx.trans hy).not_ge
        (measureReal_mono (Iio_subset_Iio r.le))
      obtain ⟨c,_,hc⟩ := intermediate_value_Icc xy
        (MorseCompactness.continuous_measureReal_Iio μ).continuousOn ⟨hx.le,hy.le⟩
      refine ⟨c,fun _ _ => ?_⟩
      rw [measureReal_def,measure_congr Iio_ae_eq_Iic.symm]
      exact hc
    · exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩
  choose c hc using choose
  have mono (i j) (p : 0 < i) (h : i ≤ j) (l : j ≤ m) : c i ≤ c j := by
    rcases h.eq_or_lt with e | e
    · rw [e]
    apply le_of_not_gt
    intro bad
    have eq := measureReal_mono (μ := μ) (Iic_subset_Iic.mpr bad.le)
    rw [hc j (by omega) l,hc i p (by omega)] at eq
    exact (mul_lt_mul_of_pos_right (show (i:ℝ) < j by exact_mod_cast e) pa).not_ge eq
  let P (t : ℝ) (i : ℕ) := i = m ∨ t ≤ c (i+1)
  have ex (t) : ∃ i, P t i := ⟨m,Or.inl rfl⟩
  let idx (t : ℝ) : Fin (m+1) :=
    ⟨Nat.find (ex t),Nat.lt_succ_of_le (Nat.find_min' (ex t) (Or.inl rfl : P t m))⟩
  have e (k : ℕ) (p : 0 < k) (l : k ≤ m) (t : ℝ) : (idx t).val < k ↔ t ≤ c k := by
    constructor
    · intro h
      have j : P t (idx t).val := Nat.find_spec (ex t)
      exact (j.resolve_left (by omega)).trans (mono _ _ (by omega) h l)
    · intro h
      have r : P t (k-1) := Or.inr (by rwa [Nat.sub_add_cancel p])
      have a : (idx t).val ≤ k-1 := Nat.find_min' (ex t) r
      omega
  let F (k : ℕ) := {t | (idx t).val < k}
  have a (k : ℕ) (p : k ≤ m+1) : MeasurableSet (F k) ∧ μ.real (F k) = k*A := by
    by_cases z : k = 0
    · simp [F,z]
    by_cases u : k = m+1
    · have w : F k = univ := eq_univ_of_forall fun t => u.symm ▸ (idx t).isLt
      rw [w,u,Nat.cast_add,Nat.cast_one,last]
      exact ⟨MeasurableSet.univ,rfl⟩
    have w : F k = Iic (c k) := Set.ext (e k (by omega) (by omega))
    rw [w,hc k (by omega) (by omega)]
    exact ⟨measurableSet_Iic,rfl⟩
  have sub (i : Fin (m+1)) : F i.val ⊆ F (i.val+1) := fun _ h => Nat.lt_succ_of_lt h
  have eq (i : Fin (m+1)) : {t | idx t = i} = F (i.val+1) \ F i.val := by
    ext t
    simp only [F,mem_ofPred_eq,Set.mem_sdiff,Fin.ext_iff]
    omega
  refine ⟨⟨idx,fun i => (eq i).symm ▸ ((a _ i.isLt).1.diff
    (a _ (Nat.le_of_lt i.isLt)).1),fun k p l => ⟨c k,e k p l⟩⟩,fun i => ?_⟩
  change μ.real {t | idx t = i} = A
  rw [eq,measureReal_sdiff (sub i) (a _ (Nat.le_of_lt i.isLt)).1,
    (a _ i.isLt).2,(a _ (Nat.le_of_lt i.isLt)).2]
  push_cast
  ring


def binVec (b : Bins m) (X : Line) (i : Fin (m+1)) : Line :=
  ((Lp.memLp X).indicator (b.sets i)).toLp _

theorem bin_apply (b : Bins m) (X : Line) (i) :
    ∀ᵐ t, binVec b X i t = if b.idx t = i then X t else 0 := by
  filter_upwards [((Lp.memLp X).indicator (b.sets i)).coeFn_toLp] with t h
  exact h.trans (by simp [indicator_apply])

theorem bin_sum (b : Bins m) (X : Line) : ∑ i, binVec b X i = X := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (binVec b X),
    ae_all_iff.mpr (bin_apply b X)] with t h k
  rw [h,Finset.sum_apply]
  simp only [k,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem bin_gram (b : Bins m) (X : Line) (i j) :
    ⟪binVec b X i,binVec b X j⟫ =
      if i = j then ⟪binVec b X i,X⟫ else 0 := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  split
  · rename_i h
    subst j
    refine integral_congr_ae ?_
    filter_upwards [bin_apply b X i] with t e
    rw [e]; split <;> simp
  · rename_i h
    apply integral_eq_zero_of_ae
    filter_upwards [bin_apply b X i,bin_apply b X j] with t hi hj
    rw [hi,hj]
    split_ifs <;> simp
    grind

theorem equal_mass (X : Line) (hx : 0 < ‖X‖^2) (m : ℕ) :
    ∃ b : Bins m, ∀ i, ⟪binVec b X i,X⟫ = ‖X‖^2 / ((m:ℝ)+1) := by
  let μ := (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (X t ^ 2)
  have i := (Lp.memLp X).integrable_sq
  have real (S : Set ℝ) (hs : MeasurableSet S) : μ.real S = ∫ t in S, X t ^ 2 := by
    rw [measureReal_def,withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal i.integrableOn (ae_of_all _ fun t => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have a : μ.real univ = ‖X‖^2 := by
    rw [real _ MeasurableSet.univ,setIntegral_univ,Riesz.sq_norm]
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top)
  let _ : NullSingletonClass μ := ⟨fun x =>
    withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  obtain ⟨b,h⟩ := quantiles μ (a.symm ▸ hx) m
  refine ⟨b,fun j => ?_⟩
  rw [← a,← h,real _ (b.sets j),← integral_indicator (b.sets j),MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bin_apply b X j] with t e
  simp only [Real.inner_apply,e,indicator_apply,mem_ofPred_eq]
  split <;> ring

/-- A partition sum equals a physical prefix or suffix as appropriate. -/
def side (b : Bins m) (X : Line) (p : Fin (m+1) → Prop) [DecidablePred p] : Line :=
  ∑ j, if p j then binVec b X j else 0

theorem side_apply (b : Bins m) (X : Line) (p : Fin (m+1) → Prop) [DecidablePred p] :
    ∀ᵐ t, side b X p t = if p (b.idx t) then X t else 0 := by
  let F := fun j => if p j then binVec b X j else 0
  have e (j) : ∀ᵐ t, F j t = if b.idx t = j then (if p j then X t else 0) else 0 := by
    filter_upwards [bin_apply b X j,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t h h₀
    unfold F
    split_ifs <;> simp_all
  filter_upwards [Lp.coeFn_finsetSum Finset.univ F,ae_all_iff.mpr e] with t h k
  change (∑ j, F j) t = _
  rw [h,Finset.sum_apply]
  simp only [k,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem passage_inner (b : Bins m) (X Y : Line) (T : Op) (k : ℕ) :
    passage (fun i j => ⟪T (binVec b X i),binVec b Y j⟫) k =
      ⟪T (side b X (fun i => i.val < k)), side b Y (fun i => k ≤ i.val)⟫ +
      ⟪T (side b X (fun i => k ≤ i.val)), side b Y (fun i => i.val < k)⟫ := by
  unfold passage side
  simp only [map_sum,sum_inner]
  simp only [inner_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i.val < k <;> by_cases c : k ≤ j.val <;>
    simp [a,c]



variable {T : Op} {K J : Kernel} {X Y : Line}

theorem passage_cut (b : Bins m) (rep : Riesz.Represents T K)
    (joint : ∀ᵐ s, ∀ᵐ t, K s t * X t * Y s = J s t) (k : ℕ) :
    let p := fun i j => ⟪T (binVec b X i),binVec b Y j⟫
    passage p k = 0 ∨ ∃ c, passage p k = ∫ s, ∫ t, gate c s t * J s t := by
  intro p
  by_cases h : 0 < k ∧ k ≤ m
  · obtain ⟨c,hc⟩ := b.cut k h.1 h.2
    right
    refine ⟨c,?_⟩
    let L := fun i : Fin (m+1) => i.val < k
    let R := fun i : Fin (m+1) => k ≤ i.val
    have l (x : Line) : ∀ᵐ t, side b x L t = if t ≤ c then x t else 0 := by
      filter_upwards [side_apply b x L] with t ht
      simpa only [L,hc] using ht
    have r (x : Line) : ∀ᵐ t, side b x R t = if c < t then x t else 0 := by
      filter_upwards [side_apply b x R] with t ht
      have e : k ≤ (b.idx t).val ↔ c < t := by simpa using not_congr (hc t)
      simpa only [R,e] using ht
    unfold p
    rw [passage_inner,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,
      ← integral_add (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) _ _)
        (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) _ _)]
    refine integral_congr_ae ?_
    filter_upwards [rep (side b X L),rep (side b X R),l Y,r Y,joint] with s a d e f js
    change ⟪T (side b X L) s,side b Y R s⟫ + ⟪T (side b X R) s,side b Y L s⟫ = _
    rw [Real.inner_apply,Real.inner_apply,a.2,d.2,e,f,← integral_mul_const,
      ← integral_mul_const,← integral_add (a.1.mul_const _) (d.1.mul_const _)]
    refine integral_congr_ae ?_
    filter_upwards [l X,r X,js] with t x y v
    rw [x,y,← v]
    unfold gate
    rcases le_or_gt s c with u|u <;> rcases le_or_gt t c with w|w <;>
      simp [u,w] <;> (split_ifs <;> grind)
  · left
    unfold passage
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ite_eq_right (by omega)

theorem bin_nonneg (b : Bins m) (rep : Riesz.Represents T K)
    (joint : ∀ᵐ s, ∀ᵐ t, K s t * X t * Y s = J s t)
    (pos : ∀ s t, 0 ≤ J s t) (i j) :
    0 ≤ ⟪T (binVec b X i),binVec b Y j⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [rep (binVec b X i),bin_apply b Y j,joint] with s a y e
  rw [Real.inner_apply,a.2,← integral_mul_const]
  apply integral_nonneg_of_ae
  filter_upwards [bin_apply b X i,e] with t x u
  rw [x,y]
  split_ifs <;> simp only [mul_zero,zero_mul,u] <;> first | exact le_rfl | exact pos _ _

/-- The bin count and crossing test are derived from the two marginal
equations of a single conjugated operator on the line. -/
theorem physical_prediction (m : ℕ) (rep : Riesz.Represents T K)
    (joint : ∀ᵐ s, ∀ᵐ t, K s t * X t * Y s = J s t)
    (hs : 0 < ‖X‖^2) (tx : T X = Y) (ty : (T†) Y = X)
    {G : ℝ → ℝ} {C : ℝ}
    (hj : Measurable (Function.uncurry J)) (hg : Measurable G)
    (hi : Integrable (fun z => |z| * G z)) (hc : 0 ≤ C)
    (hG : ∀ z, 0 ≤ G z) (h : ∀ t s, 0 ≤ J t s ∧ J t s ≤ C * G (t-s)) :
    1 - 4*((m:ℝ)+1)*(C * ∫ z, |z| * G z)/‖X‖^2 ≤ (T.singularValue m : ℝ)^2 := by
  obtain ⟨b,hb⟩ := equal_mass X hs m
  let p := fun i j => ⟪T (binVec b X i),binVec b Y j⟫
  have row (i) : ∑ j, p i j = ⟪binVec b X i,X⟫ := by
    unfold p
    rw [← inner_sum,bin_sum,← ContinuousLinearMap.adjoint_inner_right,ty]
  have col (i) : ∑ j, p j i = ⟪binVec b Y i,Y⟫ := by
    unfold p
    rw [← sum_inner,← map_sum,bin_sum,tx,real_inner_comm]
  exact prediction_of_bins T hs p (bin_nonneg b rep joint (fun t s => (h t s).1))
    (fun i => (row i).trans (hb i)) (binVec b X) (binVec b Y)
    (fun i j => by rw [row]; exact bin_gram _ _ _ _)
    (fun i j => by rw [col]; exact bin_gram _ _ _ _)
    (fun _ _ => rfl) J G C hj hg hi hc hG h (passage_cut b rep joint)

end Bins

/-- The directions required by the truncated Bessel bound can be chosen
directly by min-max. Compactness or an SVD input is unnecessary. -/
theorem directions {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E →L[ℝ] F} {τ : ℝ}
    (p : 0 < τ) (m : ℕ) (high : ∀ k < m, τ < (T.singularValue k : ℝ)) :
    ∃ x : Fin m → E, Orthonormal ℝ x ∧ ∀ j, τ ≤ ‖T (x j)‖ := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0,orthonormal_iff_ite.mpr (fun i => Fin.elim0 i),fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x,o,h⟩ := ih (fun k hk => high k (by omega))
    let V := Submodule.span ℝ (range x)
    let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range x)
    have hv : Module.rank ℝ V ≤ m :=
      (rank_span_le _).trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin _))
    let L := T ∘L Vᗮ.subtypeL
    have b : τ < ‖L‖ := (high m (by omega)).trans_le
      (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_comp_orthogonal hv))
    have e : ∃ u : Vᗮ, ‖u‖ = 1 ∧ τ < ‖L u‖ := by
      by_contra! bad
      exact b.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm p.le bad)
    obtain ⟨u,hu,r⟩ := e
    have eq (i) : ⟪x i,(u:E)⟫ = 0 :=
      (V.mem_orthogonal _).mp u.property _ (Submodule.subset_span (mem_range_self i))
    let v : Fin (m+1) → E := Fin.cons (u:E) x
    refine ⟨v,orthonormal_iff_ite.mpr ?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [v,show ‖(u:E)‖ = 1 from hu]
      · rename_i j
        simp only [v,Fin.cons_zero,Fin.cons_succ,ite_eq_right (Fin.succ_ne_zero j).symm]
        rw [real_inner_comm,eq]
      · simp [v,eq]
      · simp [v,orthonormal_iff_ite.mp o]
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [v,Fin.cons_zero] using! r.le
      | succ i => simpa only [v,Fin.cons_succ] using h i


section Cost
variable {T : Op} {K : Kernel} {Φ U : ℝ → ℝ} {C β τ : ℝ}

private theorem schur_lag {w : ℝ → ℝ} (hw : Integrable w)
    (hm : Measurable (Function.uncurry K))
    (le : ∀ t s, ‖K t s‖ ≤ ‖w (t-s)‖) :
    ∃ T : Op, Riesz.Represents T K ∧ ‖T‖ ≤ ∫ t, ‖w t‖ := by
  let c := ∫ t, ‖w t‖
  have hc : 0 ≤ c := integral_nonneg fun _ => norm_nonneg _
  have e := ofReal_integral_norm_eq_lintegral_enorm hw
  have a (t : ℝ) : (∫⁻ s, ‖K t s‖ₑ) ≤ ENNReal.ofReal c := by
    rw [show ENNReal.ofReal c = _ from e, ← lintegral_sub_left_eq_self (fun z => ‖w z‖ₑ) t]
    exact lintegral_mono fun s => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (le t s)
  have b (s : ℝ) : (∫⁻ t, ‖K t s‖ₑ) ≤ ENNReal.ofReal c := by
    rw [show ENNReal.ofReal c = _ from e, ← lintegral_sub_right_eq_self (fun z => ‖w z‖ₑ) s]
    exact lintegral_mono fun t => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (le t s)
  have repr := Compactness.schurOp_representsGen hm.aestronglyMeasurable
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ae_of_all volume a) (ae_of_all volume b)
  refine ⟨_,repr,?_⟩
  exact (Compactness.norm_schurOp_le _ _ _ _ _).trans_eq (by
    rw [ENNReal.toReal_ofReal hc, ← sq, Real.sqrt_sq hc])


/-- Truncate by height instead of selecting a separated annulus. The
parameters depend on the majorant only and work for a whole family. -/
theorem choose_height (p : 0 < τ) (hc : 0 ≤ C) (m : Measurable Φ)
    (hi : Integrable Φ) (pos : ∀ z, 0 ≤ Φ z) :
    ∃ δ > 0, ∃ N > 0, ∃ w : ℝ → ℝ, Integrable w ∧
      (∫ z, ‖w z‖) ≤ τ/2 ∧ ∀ z, δ*Φ z ≤ ‖w z‖ ∧ (N < Φ z → C*Φ z ≤ ‖w z‖) := by
  let A := ∫ z, Φ z
  have pa : 0 ≤ A := integral_nonneg pos
  let δ := τ / (4*(A+1))
  have pd : 0 < δ := by unfold δ; positivity
  let f (i : ℕ) := {z | (i:ℝ) < Φ z}.indicator Φ
  have fi (i) : Integrable (f i) := hi.indicator (measurableSet_lt measurable_const m)
  have fp (i z) : 0 ≤ f i z := indicator_nonneg (fun x _ => pos x) _
  have h : Tendsto (fun i => ∫ z, f i z) atTop (𝓝 0) := by
    have r := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => (0:ℝ))
      Φ (fun i => (fi i).1) hi (fun i => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (fp _ _)]
        unfold f; rw [indicator_apply]; split <;> first | exact le_rfl | exact pos _)
      (ae_of_all _ fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Φ z))]
          with i a
        exact (indicator_of_notMem (show z ∉ {x | (i:ℝ) < Φ x} from not_lt.mpr a) Φ).symm)
    simpa only [integral_zero] using r
  have l : Tendsto (fun i => C * ∫ z, f i z) atTop (𝓝 0) := by simpa using h.const_mul C
  obtain ⟨i,pi,b⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (l.eventually (ge_mem_nhds (show (0:ℝ) < τ/4 by positivity)))).exists
  let w (z) := δ*Φ z + C*f i z
  have e (z) : ‖w z‖ = δ*Φ z + C*f i z :=
    Real.norm_of_nonneg (add_nonneg (mul_nonneg pd.le (pos z)) (mul_nonneg hc (fp i z)))
  refine ⟨δ,pd,i,by exact_mod_cast pi,w,(hi.const_mul _).add ((fi i).const_mul _),?_,?_⟩
  · simp_rw [e]
    rw [integral_add (hi.const_mul _) ((fi i).const_mul _),integral_const_mul,integral_const_mul]
    have r : δ*A ≤ τ/4 := by
      unfold δ
      rw [div_mul_eq_mul_div]
      field_simp
      linarith
    change δ*A + _ ≤ _
    linarith
  · intro z
    rw [e]
    refine ⟨le_add_of_nonneg_right (mul_nonneg hc (fp _ _)),fun h => ?_⟩
    unfold f
    rw [indicator_of_mem (show z ∈ {x | (i:ℝ) < Φ x} from h)]
    exact le_add_of_nonneg_left (mul_nonneg pd.le (pos z))

/-- A square cost estimate from a single integrable row weight.
No L² condition on Φ near the diagonal. -/
theorem cost_kernel {R : ℝ → ℝ} {M : ℝ}
    (m : Measurable (Function.uncurry K)) (pm : 0 ≤ M)
    (mr : Measurable R) (ir : Integrable R) (pr : ∀ z, 0 ≤ R z)
    (mf : Measurable Φ) (i : Integrable Φ) (p : ∀ z, 0 ≤ Φ z)
    (b : ∀ s t, K s t ^ 2 ≤ M * R t * Φ (s-t)) :
    ∃ h : MemLp (Function.uncurry K) 2 ((volume : Measure ℝ).prod volume),
      ‖h.toLp (Function.uncurry K)‖^2 ≤ (M * ∫ z, Φ z) * (∫ t, R t) := by
  let B := fun z : ℝ × ℝ => M * R z.2 * Φ (z.1-z.2)
  have n (s t : ℝ) : 0 ≤ B (s,t) := mul_nonneg (mul_nonneg pm (pr _)) (p _)
  have eq (t : ℝ) : (∫ s, B (s,t)) = (M * ∫ z, Φ z) * R t := by
    dsimp only [B]
    rw [integral_const_mul,integral_sub_right_eq_self]
    ring
  have hi : Integrable B ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff' (show Measurable B by unfold B; fun_prop).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun t => (i.comp_sub_right t).const_mul (M * R t),?_⟩
    simp_rw [Real.norm_of_nonneg (n _ _),eq]
    exact ir.const_mul _
  have a : Integrable (fun z => Function.uncurry K z ^ 2) ((volume : Measure ℝ).prod volume) :=
    hi.mono_nonneg (m.pow_const _).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun z => b z.1 z.2)
  have h := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr a
  refine ⟨h,?_⟩
  rw [Scout3HS.norm_sq_eq_integral,integral_congr_ae
    (h.coeFn_toLp.mono fun _ e => congrArg (· ^ 2) e)]
  refine (integral_mono a hi (fun z => b z.1 z.2)).trans_eq ?_
  rw [integral_prod_symm _ hi]
  simp_rw [eq]
  rw [integral_const_mul]

/-- Uniform Hilbert-Schmidt truncation and Schur remainder. The same
constant works for all rows U with the stated bound, independently
of the size of the solution or the location of its mass. -/
theorem truncation (p : 0 < τ) (hc : 0 ≤ C) (pb : 0 < β)
    (mf : Measurable Φ) (i : Integrable Φ) (pos : ∀ z, 0 ≤ Φ z) :
    ∃ A ≥ 0, ∀ (T : Op) (K : Kernel) (U : ℝ → ℝ), Riesz.Represents T K →
      Measurable (Function.uncurry K) → Measurable U → (∀ t, U t ∈ Icc (0:ℝ) C) →
      Integrable (fun t => U t ^ β) → (∀ s t, ‖K s t‖ ≤ U t * Φ (s-t)) →
      ∃ (T' : Op) (L : ℝ × ℝ → ℝ) (h : MemLp L 2 ((volume : Measure ℝ).prod volume)),
        Riesz.Represents T' (Function.curry L) ∧ ‖T - T'‖ ≤ τ/2 ∧
        ‖h.toLp L‖^2 ≤ A * ∫ t, U t ^ β := by
  obtain ⟨δ,pd,N,pn,w,iw,sw,le⟩ := choose_height p hc mf i pos
  let M := C^2 * N / δ^β
  have pm : 0 ≤ M := by unfold M; positivity
  refine ⟨M * ∫ z, Φ z,mul_nonneg pm (integral_nonneg pos),?_⟩
  intro T K U rep m mu bu ui major
  let L := fun s t => if δ ≤ U t ∧ Φ (s-t) ≤ N then K s t else 0
  have ml : Measurable (Function.uncurry L) :=
    Measurable.ite ((measurableSet_le measurable_const (mu.comp measurable_snd)).inter
      (measurableSet_le (mf.comp (measurable_fst.sub measurable_snd)) measurable_const))
        m measurable_const
  have b (s t) : L s t ^ 2 ≤ M * U t ^ β * Φ (s-t) := by
    have pu := (bu t).1
    have pf := pos (s-t)
    unfold L
    split
    · rename_i h
      have a : C^2 * N ≤ M * U t ^ β := by
        unfold M
        rw [div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos pd _)]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow pd.le h.1 pb.le) (by positivity)
      have q := (major s t).trans (mul_le_mul_of_nonneg_right (bu t).2 pf)
      rw [Real.norm_eq_abs] at q
      calc
        _ = |K s t|^2 := (sq_abs _).symm
        _ ≤ (C * Φ (s-t))^2 := pow_le_pow_left₀ (abs_nonneg _) q _
        _ = C^2 * Φ (s-t) * Φ (s-t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h.2 (sq_nonneg C)).trans a) pf
    · simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact mul_nonneg (mul_nonneg pm (Real.rpow_nonneg pu _)) pf
  obtain ⟨h,cost⟩ := cost_kernel ml pm (mu.pow_const _) ui
    (fun x => Real.rpow_nonneg (bu x).1 _) mf i pos b
  have e (s t) : ‖K s t - L s t‖ ≤ ‖w (s-t)‖ := by
    unfold L
    split
    · rw [sub_self,norm_zero]; exact norm_nonneg _
    · rename_i h
      rw [sub_zero]
      by_cases a : δ ≤ U t
      · exact (major s t).trans ((mul_le_mul_of_nonneg_right (bu t).2 (pos _)).trans
          ((le _).2 (lt_of_not_ge fun g => h ⟨a,g⟩)))
      · exact (major s t).trans ((mul_le_mul_of_nonneg_right (le_of_not_ge a) (pos _)).trans
          (le _).1)
  obtain ⟨R,hr,n⟩ := schur_lag (K := fun s t => K s t - L s t) iw (m.sub ml) e
  let T' := Scout3HS.L2KernelOp h
  have r : Riesz.Represents T' L := (hs_compact_represents h).2
  refine ⟨T',Function.uncurry L,h,r,?_,cost⟩
  rw [representsGen_eq (representsGen_sub rep r) hr]
  exact n.trans sw

end Cost

section PhysicalIndex
variable {T : Op} {K : Kernel} {X Y : Line}

/-- The transpose ground state follows by Fubini from the same
nonnegative represented kernel, without a second representation input. -/
theorem transpose_ground (rep : Riesz.Represents T K)
    (mk : Measurable (Function.uncurry K)) (pk : ∀ s t, 0 ≤ K s t)
    (eq : ∀ᵐ t, X t = ∫ s, K s t * Y s) : (T†) Y = X := by
  apply ext_inner_right ℝ
  intro f
  let F : ℝ × ℝ → ℝ := fun p => K p.1 p.2 * f p.2 * Y p.1
  have hF : Integrable F (volume.prod volume) := by
    have hm : Measurable F :=
      (mk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).mul
        ((Lp.stronglyMeasurable Y).measurable.comp measurable_fst)
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [rep f] with s hs
      exact hs.1.mul_const (Y s)
    · refine ((Lp.memLp (T |f|)).integrable_mul (Lp.memLp |Y|)).congr ?_
      filter_upwards [rep |f|,Lp.coeFn_abs Y] with s hs hY
      change T |f| s * (|Y| : Line) s = _
      rw [hs.2,hY,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs f] with t ht
      simp only [ht,F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pk _ _)]
  rw [ContinuousLinearMap.adjoint_inner_left,MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  calc
    _ = ∫ s, ∫ t, F (s,t) := by
      apply integral_congr_ae
      filter_upwards [rep f] with s hs
      rw [Real.inner_apply,hs.2,mul_comm,← integral_mul_const]
    _ = ∫ t, ∫ s, F (s,t) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [eq] with t ht
      rw [Real.inner_apply,ht,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with s
      unfold F
      ring

def weight (P : ℝ) (u : ℝ → ℝ) (t : ℝ) := u t ^ ((P-1)/2)
def gramRoot (P : ℝ) (u : ℝ → ℝ) (t : ℝ) := u t ^ ((P+1)/2)
def adjKernel (P Q : ℝ) (u v G : ℝ → ℝ) (s t : ℝ) :=
  weight P u t * G (t-s) * weight Q v s

/-- Unnormalized cylindrical data. G includes the angular mass. -/
structure Joint (P Q : ℝ) (u v G : ℝ → ℝ) : Prop where
  p : 0 < P
  q : 0 < Q
  pu : ∀ t, 0 < u t
  pv : ∀ s, 0 < v s
  pg : ∀ z, 0 ≤ G z
  mu : Measurable u
  mv : Measurable v
  mg : Measurable G
  eu : Integrable (fun t => u t ^ (P+1))
  ev : Integrable (fun s => v s ^ (Q+1))
  left : ∀ t, u t = ∫ s, G (t-s) * v s ^ Q
  right : ∀ s, v s = ∫ t, G (t-s) * u t ^ P

variable {P Q : ℝ} {u v G : ℝ → ℝ}

theorem gram_mem (mu : Measurable u) (pu : ∀ t, 0 < u t)
    (iu : Integrable (fun t => u t ^ (P+1))) : MemLp (gramRoot P u) 2 volume := by
  apply (memLp_two_iff_integrable_sq (mu.pow_const _).aestronglyMeasurable).mpr
  refine iu.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← rpow_mul_natCast (pu _).le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]

theorem weights (pu : ∀ t, 0 < u t) (P t : ℝ) :
    weight P u t * gramRoot P u t = u t ^ P ∧
    weight P u t * u t = gramRoot P u t := by
  rw [weight,gramRoot,← rpow_add (pu _),← Real.rpow_add_one (pu _).ne']
  constructor <;> congr 1 <;> ring

namespace Joint
variable (d : Joint P Q u v G)
def rootX := (gram_mem d.mu d.pu d.eu).toLp _
def rootY := (gram_mem d.mv d.pv d.ev).toLp _
def S (P : ℝ) (u : ℝ → ℝ) := ∫ t, u t ^ (P+1)

theorem xae : d.rootX =ᵐ[volume] gramRoot P u := (gram_mem d.mu d.pu d.eu).coeFn_toLp
theorem yae : d.rootY =ᵐ[volume] gramRoot Q v := (gram_mem d.mv d.pv d.ev).coeFn_toLp

theorem energy : ‖d.rootX‖^2 = S P u := by
  rw [Riesz.sq_norm]
  refine integral_congr_ae ?_
  filter_upwards [d.xae] with t ht
  rw [ht,gramRoot,← rpow_mul_natCast (d.pu _).le,Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]

include d in
theorem positive : 0 < S P u := by
  simpa only [setIntegral_univ,S] using Hardy.integral_pos_on (s := univ) (by simp)
    d.eu.integrableOn (ae_of_all _ fun _ => rpow_pos_of_pos (d.pu _) _)

include d in
theorem measK : Measurable (Function.uncurry (adjKernel P Q u v G)) :=
  (((d.mu.comp measurable_snd).pow_const _).mul
    (d.mg.comp (measurable_snd.sub measurable_fst))).mul ((d.mv.comp measurable_fst).pow_const _)

include d in
theorem pk (s t) : 0 ≤ adjKernel P Q u v G s t :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (d.pu t).le _) (d.pg _))
    (Real.rpow_nonneg (d.pv s).le _)

theorem ground (rep : Riesz.Represents T (adjKernel P Q u v G)) :
    T d.rootX = d.rootY ∧ (T†) d.rootY = d.rootX := by
  constructor
  · apply Lp.ext
    filter_upwards [rep d.rootX,d.yae] with s hs he
    rw [hs.2,he,← (weights d.pv Q s).2]
    conv_rhs => rhs; rw [d.right]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [d.xae] with t ht
    rw [ht,adjKernel,← (weights d.pu P t).1]
    ring
  · apply transpose_ground rep d.measK d.pk
    filter_upwards [d.xae] with t ht
    rw [ht,← (weights d.pu P t).2]
    conv_lhs => rhs; rw [d.left]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [d.yae] with s hs
    rw [hs,adjKernel,← (weights d.pv Q s).1]
    ring

include d in
theorem prediction (m : ℕ) (rep : Riesz.Represents T (adjKernel P Q u v G))
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ t s, u t ^ P * v s ^ Q ≤ C)
    (hi : Integrable (fun z => |z| * G z)) :
    1 - 4*((m:ℝ)+1)*(C * ∫ z, |z| * G z)/S P u ≤ (T.singularValue m : ℝ)^2 := by
  let J := fun s t => u t ^ P * v s ^ Q * G (t-s)
  let R := fun z => G (-z)
  have a : ∀ᵐ s, ∀ᵐ t, adjKernel P Q u v G s t * d.rootX t * d.rootY s = J s t := by
    filter_upwards [d.yae] with s hs
    filter_upwards [d.xae] with t ht
    unfold J
    rw [ht,hs,adjKernel,← (weights d.pu P t).1,← (weights d.pv Q s).1]
    ring
  have b : Measurable (Function.uncurry J) :=
    (((d.mu.comp measurable_snd).pow_const _).mul
      ((d.mv.comp measurable_fst).pow_const _)).mul
        (d.mg.comp (measurable_snd.sub measurable_fst))
  have i : Integrable (fun z => |z| * R z) := by simpa [R] using hi.comp_neg
  have e : (∫ z, |z| * R z) = ∫ z, |z| * G z := by
    simpa [R] using integral_neg_eq_self (fun z => |z| * G z) volume
  rw [← e,← d.energy]
  obtain ⟨x,y⟩ := d.ground rep
  refine physical_prediction m rep a (d.energy.symm ▸ d.positive) x y b
    (d.mg.comp measurable_neg) i hc (fun _ => d.pg _) ?_
  intro s t
  unfold J R
  rw [neg_sub]
  exact ⟨mul_nonneg (mul_nonneg (Real.rpow_nonneg (d.pu _).le _)
    (Real.rpow_nonneg (d.pv _).le _)) (d.pg _),
    mul_le_mul_of_nonneg_right (bound _ _) (d.pg _)⟩

end Joint
end PhysicalIndex

/-! ## Bounds for both rows of the physical cylindrical system -/

section StripBounds
variable {α a b ω P Q c : ℝ} {u v F : ℝ → ℝ} {n : ℕ}

private theorem past_int (hc : 0 < c) (hi : Integrable F) (t : ℝ) :
    IntegrableOn (fun x => exp (c*x) * F x) (Iio t) := by
  refine hi.integrableOn.bdd_mul (c := exp (c*t)) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le)

private theorem past_exp {D : ℝ} (hd : 0 < D) (T : ℝ) :
    IntegrableOn (fun s => exp (D*(s-T))) (Iic T) ∧
      (∫ s in Iic T, exp (D*(s-T))) = 1/D := by
  simp_rw [mul_sub, exp_sub]
  refine ⟨(integrableOn_exp_mul_Iic hd T).div_const _, ?_⟩
  rw [integral_div,integral_exp_mul_Iic hd]
  field_simp

private theorem mode_lower (ha : 0 < a) (hp : 0 < α) (hi : Integrable F)
    {x : ℝ} (h : ∀ y, y < x → exp (α*(y-x)) * F x ≤ F y) :
    F x/(a+α) ≤ past a F x := by
  obtain ⟨i,e⟩ := past_exp (add_pos ha hp) x
  rw [← setIntegral_congr_set Iio_ae_eq_Iic] at e
  rw [past,← integral_const_mul,show F x/(a+α) = 1/(a+α)*F x by ring,← e,← integral_mul_const]
  refine integral_mono_ae ((i.mono_set Iio_subset_Iic_self).mul_const _)
    ((past_int ha hi x).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h y hy) (exp_pos _).le) (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

private theorem lag_nonneg (hp : 0 < α) (ho : α < min 2 (n : ℝ)) (a b z : ℝ) :
    0 ≤ seriesLag n α a b z := by
  by_cases hz : z = 0
  · simp [seriesLag, Compactness.cylG0, hz]
  simp only [seriesLag,Compactness.cylG0,ite_eq_right hz]
  exact mul_nonneg (exp_pos _).le (Riesz.omega_pos hp ho.le
    ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))⟩).le

theorem row_lower (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 < ω) (hP : a*(P+1) = n) (hu : Profile P u) (hv : ∀ s, 0 < v s)
    (dec : RadialDecrease a u)
    (eq : ∀ t, v t = ω * ∫ s, seriesLag n α a b (t-s) * u s ^ P) (t : ℝ) :
    ω/n * u t ^ P ≤ v t := by
  have lower : u t ^ P / (a+a*P) ≤ past a (fun s => u s ^ P) t := by
    refine mode_lower ha (mul_pos ha hu.exponent) hu.source.integ ?_
    intro y hy
    refine (mul_le_mul_of_nonneg_left (dec.source hu y t hy) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← exp_add,show a*P*(y-t) + a*P*(t-y) = 0 by ring,exp_zero,one_mul]
  have h := first_mode_le hp ho hw hu.source (modes_of_integral hp ho ha hb hw hu.source hv eq) t
  refine le_trans ?_ h
  rw [show ω/n * u t ^ P = ω * (u t ^ P / (a+a*P)) by rw [← hP,show a*(P+1)=a+a*P by ring]; ring]
  refine mul_le_mul_of_nonneg_left (lower.trans (le_add_of_nonneg_right ?_)) hw.le
  exact mul_nonneg (exp_pos _).le (integral_nonneg fun x =>
    mul_nonneg (exp_pos _).le (hu.source.nonneg x))

structure Strip (n : ℕ) (α a b ω P Q : ℝ) : Prop where
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  ha : 0 < a
  hb : 0 < b
  hw : 0 < ω
  hP : a*(P+1) = n
  hQ : b*(Q+1) = n
  p : 0 < P
  q : 0 < Q
  pq : 1 < P*Q
  ab : b < a*P
  ba : a < b*Q
  sub : a*Q < b
  small : Q ≤ 1

structure Sol (n : ℕ) (α a b ω P Q : ℝ) (u v : ℝ → ℝ) : Prop where
  hu : Profile P u
  hv : Profile Q v
  du : RadialDecrease a u
  dv : RadialDecrease b v
  left : ∀ t, u t = ω * ∫ s, seriesLag n α b a (t-s) * v s ^ Q
  right : ∀ t, v t = ω * ∫ s, seriesLag n α a b (t-s) * u s ^ P

def cap (n : ℕ) (ω P Q : ℝ) := (ω/n * (ω/n)^Q) ^ (-(1 / (P * Q - 1)))

variable (h : Strip n α a b ω P Q) (d : Sol n α a b ω P Q u v)

include h in
theorem Strip.coeff : 0 < ω / n :=
  div_pos h.hw (h.hp.trans (lt_min_iff.mp h.ho).2)

include h in
theorem Strip.cap_pos : 0 < cap n ω P Q :=
  rpow_pos_of_pos (mul_pos h.coeff (rpow_pos_of_pos h.coeff _)) _

include h d in
theorem Strip.maxima (t : ℝ) : u t ≤ cap n ω P Q ∧ v t ≤ cap n ω Q P := by
  have l := row_lower h.hp h.ho h.hb h.ha h.hw h.hQ d.hv d.hu.pos d.dv d.left t
  have r := row_lower h.hp h.ho h.ha h.hb h.hw h.hP d.hu d.hv.pos d.du d.right t
  simpa only [cap,mul_comm Q P] using MorseCompactness.universal_sup_upper h.p h.q h.pq
    h.coeff h.coeff (d.hu.pos t) (d.hv.pos t) l r

include h in
theorem Strip.valley :
    ∃ C > 0, ∃ K > 0, ∃ δ > 0, ∀ (u v : ℝ → ℝ), Sol n α a b ω P Q u v →
      let L := past a (fun s => u s ^ P)
      let N := future a (fun s => v s ^ Q)
      (∀ t, ω * L t ≤ v t ∧ ω * N t ≤ u t ∧
        L t * N t ≤ C * (u t ^ (P+1) + v t ^ (Q+1)) ∧
        v t ≤ C * (L t + u t ^ (b/a)) ∧ u t ≤ C * (N t + v t ^ Q) ∧
        HasDerivAt L (u t ^ P - a * L t) t ∧ HasDerivAt N (a * N t - v t ^ Q) t) ∧
      ∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ δ) →
        (∀ t ∈ S, u t ≤ K * L t ^ Q ∧ K * u t ^ P < L t ∧ deriv L t ≤ -(a/2) * L t) ∨
        (∀ t ∈ S, L t ≤ K * u t ^ P ∧ K * L t ^ Q < u t ∧ a/2 * N t ≤ deriv N t) := by
  obtain ⟨C,pc,K,pk,δ,pd,V⟩ := valley_of_integral h.hp h.ho h.ha h.hb zero_lt_one h.hw
    h.hP h.hQ h.pq h.p h.q h.ab h.ba h.sub h.cap_pos
  simp only [one_mul] at V
  exact ⟨C,pc,K,pk,δ,pd,fun x y D => V x y D.hu D.hv
    (fun t => (h.maxima D t).1) D.du D.dv D.left D.right⟩

end StripBounds

section Lag
variable {α a b ω P Q : ℝ} {u v : ℝ → ℝ} {n : ℕ}

def rate (a b z : ℝ) := a * max z 0 + b * max (-z) 0

theorem lag_neg (n : ℕ) (α a b z : ℝ) :
    seriesLag n α a b (-z) = seriesLag n α b a z := by
  by_cases e : z = 0
  · simp [seriesLag,cylG0,e]
  simp only [seriesLag,cylG0,ite_eq_right e,ite_eq_right (neg_ne_zero.mpr e),
    neg_neg,abs_neg,show -a * max (-z) 0 - b * max z 0 = -b * max z 0 - a * max (-z) 0 by ring]

theorem lag_tilt (n : ℕ) (α a b z θ : ℝ) :
    exp (θ * rate a b z) * seriesLag n α a b z =
      seriesLag n α ((1-θ)*a) ((1-θ)*b) z := by
  by_cases e : z = 0
  · simp [seriesLag,cylG0,e]
  simp only [seriesLag,cylG0,ite_eq_right e,←mul_assoc,←exp_add,rate]
  ring_nf

theorem lag_int (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (ha : 0 < a) (hb : 0 < b) :
    Integrable (seriesLag n α a b) := by
  let k := seriesLag n α a 0
  let g := residual k
  have i : Integrable g := (series_error hp ho ha).1
  refine (((shape_integrable hb ha).add i.norm).add i.comp_neg.norm).mono'
    (seriesLag_measurable _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [volume.ae_ne (0:ℝ)] with z hz
  have p : seriesLag n α a b z = exp (-b * max (-z) 0) * k z := by
    simp only [k,seriesLag,cylG0,ite_eq_right hz,zero_mul,sub_zero,← mul_assoc,← exp_add]
    ring_nf
  have e : exp (-b * max (-z) 0) * exp (-a * max z 0) = shape b a z := by
    rw [← exp_add,shape,show min z 0 = -max (-z) 0 by grind]
    ring_nf
  have l := shape_le hb.le ha.le z
  rw [Real.norm_of_nonneg (lag_nonneg hp ho _ _ _),p]
  refine (mul_le_mul_of_nonneg_left (kernel_bounds (l:=a) hp ho hz).2 (exp_pos _).le).trans ?_
  change _ ≤ shape b a z + ‖g z‖ + ‖g (-z)‖
  rw [←mul_assoc,e,mul_add,mul_add,mul_one]
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) l))
    (mul_le_of_le_one_left (norm_nonneg _) l)

theorem lag_moment (hp : 0 < α) (ho : α < min 2 (n:ℝ)) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun z => |z| * seriesLag n α a b z) := by
  have p : 0 < min a b := lt_min ha hb
  have m := seriesLag_measurable n α a b
  refine ((lag_int hp ho (mul_pos (show 0 < 1-(1:ℝ)/2 by norm_num) ha)
    (mul_pos (by norm_num : 0 < 1-(1:ℝ)/2) hb)).const_mul (2/min a b)).mono'
      (by fun_prop) (ae_of_all _ fun z => ?_)
  have w : min a b * |z| ≤ rate a b z := by
    rw [rate,show |z| = max z 0 + max (-z) 0 by cases le_total z 0 <;> grind,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_max_right _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_right _ _))
  have h : |z| ≤ 2 / min a b * exp (1 / 2 * rate a b z) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    nlinarith [add_one_le_exp (1 / 2 * rate a b z)]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (lag_nonneg hp ho _ _ _)),
    ← lag_tilt,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (lag_nonneg hp ho _ _ _)

theorem energy_int (h : Profile P u) : Integrable (fun t => u t ^ (P+1)) := by
  obtain ⟨_,b⟩ := h.bound
  simp_rw [fun t => Real.rpow_add_one (h.pos t).ne' P]
  exact h.source.integ.mul_bdd h.diff.continuous.aestronglyMeasurable (ae_of_all _ b)

def lag (n : ℕ) (α a b ω z : ℝ) := ω * seriesLag n α b a z

variable (h : Strip n α a b ω P Q) (d : Sol n α a b ω P Q u v)

include h d in
theorem Strip.joint : Joint P Q u v (lag n α a b ω) where
  p := h.p
  q := h.q
  pu := d.hu.pos
  pv := d.hv.pos
  pg := fun z => mul_nonneg h.hw.le (lag_nonneg h.hp h.ho _ _ z)
  mu := d.hu.diff.continuous.measurable
  mv := d.hv.diff.continuous.measurable
  mg := measurable_const.mul (seriesLag_measurable _ _ _ _)
  eu := energy_int d.hu
  ev := energy_int d.hv
  left t := by
    simp only [lag,mul_assoc,integral_const_mul,d.left t]
  right s := by
    simp only [lag,show ∀ t, seriesLag n α b a (t-s) = seriesLag n α a b (s-t) from
      fun t => by rw [← lag_neg,neg_sub],mul_assoc,integral_const_mul,d.right s]

end Lag

section Majorant
variable {α a b ω P Q : ℝ} {u v : ℝ → ℝ} {n : ℕ}

def factor (n : ℕ) (α a b P : ℝ) := max 1 (radialFactor n α a b (a*P))

theorem factor_pos (n : ℕ) (α a b P : ℝ) :
    0 < factor n α a b P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

variable (h : Strip n α a b ω P Q) (d : Sol n α a b ω P Q u v)

include h d in
theorem Strip.translated (t s : ℝ) :
    v t ≤ factor n α a b P * exp (rate b a (t-s)) * v s := by
  have f := factor_pos n α a b P
  rcases lt_or_ge s t with e | e
  · rw [rate,max_eq_left (sub_nonneg.mpr e.le),max_eq_right
      (neg_nonpos.mpr (sub_nonneg.mpr e.le)),mul_zero,add_zero]
    exact (d.dv s t e).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _)) (d.hv.pos _).le)
  · have p : ∀ z, 0 < u z ^ P := fun z => rpow_pos_of_pos (d.hu.pos _) _
    have k := radial_mode_upper h.hp h.ho h.ha h.hb (mul_pos h.ha h.p) h.hw d.hu.source p
      d.hv.pos (d.du.source d.hu) d.right t
    have eq := modes_of_integral h.hp h.ho h.ha h.hb h.hw d.hu.source d.hv.pos d.right
    have r := first_mode_le h.hp h.ho h.hw d.hu.source eq s
    rw [rate,max_eq_right (sub_nonpos.mpr e),mul_zero,zero_add,neg_sub,max_eq_left (sub_nonneg.mpr e)]
    refine k.trans ?_
    let M := mode a b (fun x => u x ^ P)
    let A := factor n α a b P
    calc
      _ ≤ (ω*A)*M t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h.hw.le) (add_nonneg
          (mul_nonneg (exp_pos _).le (integral_nonneg fun z =>
            mul_nonneg (exp_pos _).le (d.hu.source.nonneg z)))
          (mul_nonneg (exp_pos _).le (integral_nonneg fun z =>
            mul_nonneg (exp_pos _).le (d.hu.source.nonneg z))))
      _ ≤ (ω*A)*(exp (a*(s-t))*M s) :=
        mul_le_mul_of_nonneg_left (mode_backward h.ha h.hb d.hu.source e) (mul_pos h.hw f).le
      _ = A*exp (a*(s-t))*(ω*M s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r (mul_pos f (exp_pos _)).le

def κ (P Q : ℝ) := (P*Q-1)/2
def θ (Q : ℝ) := (1-Q)/2
def multiplier (n : ℕ) (α a b ω P Q : ℝ) := (factor n α a b P / (ω/n)) ^ θ Q * ω
def major (n : ℕ) (α a b ω P Q z : ℝ) :=
  multiplier n α a b ω P Q * seriesLag n α ((1-θ Q)*a) ((1-θ Q)*b) z

include h in
theorem Strip.kpos : 0 < κ P Q := half_pos (sub_pos.mpr h.pq)

include h in
theorem Strip.majorant :
    Measurable (major n α a b ω P Q) ∧ Integrable (major n α a b ω P Q) ∧
      ∀ z, 0 ≤ major n α a b ω P Q z := by
  have p : 0 < 1-θ Q := by unfold θ; linarith [h.q]
  have m : 0 < multiplier n α a b ω P Q := mul_pos
    (rpow_pos_of_pos (div_pos (factor_pos ..) h.coeff) _) h.hw
  exact ⟨measurable_const.mul (seriesLag_measurable _ _ _ _),
    (lag_int h.hp h.ho (mul_pos p h.ha) (mul_pos p h.hb)).const_mul _,
    fun z => mul_nonneg m.le (lag_nonneg h.hp h.ho _ _ z)⟩

theorem split_weights (hu : ∀ t, 0 < u t) (hv : ∀ s, 0 < v s) (P Q t s : ℝ) :
    weight P u t * weight Q v s =
    u t ^ κ P Q * (u t ^ P / v s) ^ θ Q := by
  rw [Real.div_rpow (rpow_pos_of_pos (hu _) _).le (hv _).le,
    ← rpow_mul (hu _).le,div_eq_mul_inv,← mul_assoc,← rpow_add (hu _),← rpow_neg (hv _).le]
  unfold weight κ θ
  ring_nf

include h d in
theorem Strip.bound (s t : ℝ) :
    ‖adjKernel P Q u v (lag n α a b ω) s t‖ ≤ u t ^ κ P Q * major n α a b ω P Q (s-t) := by
  let c := factor n α a b P / (ω/n)
  have pc : 0 < c := div_pos (factor_pos ..) h.coeff
  have w : u t ^ P / v s ≤ c * exp (rate b a (t-s)) := by
    rw [div_le_iff₀ (d.hv.pos s)]
    unfold c
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div, le_div_iff₀ h.coeff,mul_comm (u t ^ P)]
    exact (row_lower h.hp h.ho h.ha h.hb h.hw h.hP d.hu d.hv.pos d.du d.right t).trans
      (h.translated d t s)
  have r := Real.rpow_le_rpow (div_pos (rpow_pos_of_pos (d.hu.pos t) P) (d.hv.pos s)).le
    w (div_nonneg (sub_nonneg.mpr h.small) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.norm_of_nonneg ((h.joint d).pk _ _),adjKernel,mul_right_comm,
    split_weights d.hu.pos d.hv.pos]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r
    (Real.rpow_nonneg (d.hu.pos t).le _)) ((h.joint d).pg _)).trans_eq ?_
  rw [Real.mul_rpow pc.le (exp_pos _).le,←exp_mul,mul_comm (rate _ _ _),major,
    ← neg_sub t s,lag_neg,← lag_tilt]
  unfold lag multiplier c θ
  ring

end Majorant

section StripIndex

variable {T : Op} {α a b ω P Q τ : ℝ} {u v G : ℝ → ℝ} {n m : ℕ}

/-- The radial count at a strict singular-value threshold. -/
structure Index (T : Op) (τ : ℝ) (m : ℕ) : Prop where
  high : ∀ k < m, τ < (T.singularValue k : ℝ)
  low : (T.singularValue m : ℝ) ≤ τ

theorem Index.unique {k : ℕ} (i : Index T τ m) (j : Index T τ k) : m = k :=
  le_antisymm (le_of_not_gt fun h => (i.high _ h).not_ge j.low)
    (le_of_not_gt fun h => (j.high _ h).not_ge i.low)

theorem Index.exists_of_cost {R : ℝ} (p : 0 < τ)
    (cost : ∀ k : ℕ, (∀ j < k, τ < (T.singularValue j : ℝ)) → (k:ℝ) * (τ/2)^2 ≤ R) :
    ∃ m, Index T τ m := by
  classical
  have e : ∃ k, (T.singularValue k : ℝ) ≤ τ := by
    by_contra! hi
    obtain ⟨k,h⟩ := exists_nat_gt (R / (τ/2)^2)
    exact (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < (τ/2)^2)).mp h))
      (cost k fun j _ => hi j)
  exact ⟨Nat.find e,fun _ hj => lt_of_not_ge (Nat.find_min e hj),Nat.find_spec e⟩

theorem Joint.index_pos (d : Joint P Q u v G)
    (rep : Riesz.Represents T (adjKernel P Q u v G)) (lt : τ < 1) (i : Index T τ m) :
    1 ≤ m := by
  by_contra! hm
  obtain ⟨x,y⟩ := d.ground rep
  have p : 0 < ‖d.rootX‖ := by
    have a := d.positive
    rw [← d.energy] at a
    nlinarith [norm_nonneg d.rootX]
  have norm : ‖d.rootY‖ = ‖d.rootX‖ := by
    have r := ContinuousLinearMap.adjoint_inner_left T d.rootX d.rootY
    rw [x,y,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at r
    nlinarith [norm_nonneg d.rootY]
  have l := i.low
  rw [show m = 0 by omega,ContinuousLinearMap.singularValue_zero] at l
  have r := T.le_opNorm d.rootX
  rw [x,norm] at r
  exact (lt_irrefl _ (r.trans_lt (mul_lt_of_lt_one_left p (lt_of_le_of_lt l lt))))

def Level (n : ℕ) (ω P Q : ℝ) := cap n ω P Q ^ P * cap n ω Q P ^ Q
def Cost (n : ℕ) (α a b ω P Q : ℝ) :=
  Level n ω P Q * ∫ z, |z| * lag n α a b ω z

variable (h : Strip n α a b ω P Q) (d : Sol n α a b ω P Q u v)

include h in
theorem Strip.level_nn : 0 ≤ Level n ω P Q := by
  have pv : 0 < cap n ω Q P :=
    rpow_pos_of_pos (mul_pos h.coeff (rpow_pos_of_pos h.coeff _)) _
  exact mul_nonneg (Real.rpow_nonneg h.cap_pos.le _) (Real.rpow_nonneg pv.le _)

include h in
theorem Strip.cost_nn : 0 ≤ Cost n α a b ω P Q :=
  mul_nonneg h.level_nn (integral_nonneg fun z => mul_nonneg (abs_nonneg z)
    (mul_nonneg h.hw.le (lag_nonneg h.hp h.ho _ _ _)))

include h d in
theorem Strip.cut (rep : Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)))
    (i : Index T τ m) :
    1 - 4*((m:ℝ)+1)*Cost n α a b ω P Q / Joint.S P u ≤ τ ^ 2 := by
  refine le_trans ((h.joint d).prediction m rep h.level_nn ?_ ?_)
    (pow_le_pow_left₀ (NNReal.coe_nonneg _) i.low 2)
  · intro t s
    exact mul_le_mul (Real.rpow_le_rpow (d.hu.pos t).le (h.maxima d t).1 h.p.le)
      (Real.rpow_le_rpow (d.hv.pos s).le (h.maxima d s).2 h.q.le)
      (Real.rpow_nonneg (d.hv.pos _).le _) (Real.rpow_nonneg h.cap_pos.le _)
  · refine ((lag_moment h.hp h.ho h.hb h.ha).const_mul ω).congr (ae_of_all _ fun z => ?_)
    unfold lag
    ring

include h d in
theorem Strip.operator :
    ∃ T : Op, Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)) := by
  obtain ⟨_,i,p⟩ := h.majorant
  obtain ⟨T,r,_⟩ := schur_lag (i.const_mul (cap n ω P Q ^ κ P Q)) (h.joint d).measK
    (fun s t => (h.bound d s t).trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (d.hu.pos t).le (h.maxima d t).1 h.kpos.le) (p _)).trans
        (le_abs_self _)))
  exact ⟨T,r⟩

include h in
theorem Strip.uniform_cost (p : 0 < τ) :
    ∃ A ≥ 0, ∀ (u v : ℝ → ℝ), Sol n α a b ω P Q u v →
      ∀ T : Op, Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)) →
      ∀ m : ℕ, (∀ k < m, τ < (T.singularValue k : ℝ)) →
        (m:ℝ) * (τ/2)^2 ≤ A * Joint.S P u := by
  let β := (P+1)/κ P Q
  have pb : 0 < β := div_pos (add_pos h.p zero_lt_one) h.kpos
  obtain ⟨mf,i,pos⟩ := h.majorant
  obtain ⟨A,pa,w⟩ := truncation p (Real.rpow_nonneg h.cap_pos.le (κ P Q)) pb mf i pos
  refine ⟨A,pa,?_⟩
  intro u v D T rep m hi
  let U := fun t => u t ^ κ P Q
  have b (t) : U t ∈ Icc (0:ℝ) (cap n ω P Q ^ κ P Q) :=
    ⟨Real.rpow_nonneg (D.hu.pos _).le _,
      Real.rpow_le_rpow (D.hu.pos t).le (h.maxima D t).1 h.kpos.le⟩
  have e : (fun t => U t ^ β) = fun t => u t ^ (P+1) := by
    ext t
    unfold U
    rw [←Real.rpow_mul (D.hu.pos t).le]
    rw [show κ P Q * β = P+1 by unfold β; field_simp [h.kpos.ne']]
  have l : Integrable (fun t => U t ^ β) := e.symm ▸ energy_int D.hu
  obtain ⟨_,_,k,r,near,c⟩ := w T _ U rep (h.joint D).measK
    (D.hu.diff.continuous.measurable.pow_const _) b l (h.bound D)
  obtain ⟨x,ox,high⟩ := directions p m hi
  rw [e] at c
  exact (truncated_index p k r near ox high).trans c

include h in
/-- Both directions with constants independent of the solution.
The existence of an operator, a finite count and test directions is derived. -/
theorem Strip.index_energy (p : 0 < τ) (lt : τ < 1) :
    ∃ A ≥ 0, ∀ (u v : ℝ → ℝ), Sol n α a b ω P Q u v →
      ∃ (T : Op) (m : ℕ), Riesz.Represents T (adjKernel P Q u v (lag n α a b ω)) ∧
        Index T τ m ∧ 1 ≤ m ∧
        Joint.S P u ≤ (8 * Cost n α a b ω P Q / (1 - τ^2)) * m ∧
        (m:ℝ) ≤ (A / (τ/2)^2) * Joint.S P u := by
  obtain ⟨A,pa,c⟩ := h.uniform_cost p
  refine ⟨A,pa,?_⟩
  intro u v D
  obtain ⟨T,r⟩ := h.operator D
  obtain ⟨m,i⟩ := Index.exists_of_cost p (c u v D T r)
  have pm := (h.joint D).index_pos r lt i
  refine ⟨T,m,r,i,pm,?_⟩
  exact Secant.index_energy pm (h.joint D).positive h.cost_nn p lt (h.cut D r i)
    le_rfl (c u v D T r m i.high)

end StripIndex

section GlobalStrip

variable {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
  {n : ℕ} {α a b ω P Q τ : ℝ}

/-- The only topological input here is compactness at bounded energy.
The cut, strict positivity of energy and nonzero index all follow from the equations. -/
theorem bounded_index_compactness (h : Strip n α a b ω P Q) (p : 0 < τ) (lt : τ < 1)
    (F : Set Z) (u v : Z → ℝ → ℝ) (index : Z → ℕ)
    (sol : ∀ x ∈ F, Sol n α a b ω P Q (u x) (v x))
    (count : ∀ x ∈ F, ∃ T : Op, Riesz.Represents T (adjKernel P Q (u x) (v x)
      (lag n α a b ω)) ∧ Index T τ (index x))
    (compact : ∀ R, IsCompact {x ∈ F | Joint.S P (u x) ≤ R})
    {m : ℕ} {z : ℕ → Z} (mem : ∀ i, z i ∈ F) (bound : ∀ i, index (z i) ≤ m) :
    ∃ x ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 x) := by
  refine Global.bounded_index_compactness (energy := fun x => Joint.S P (u x))
    h.cost_nn p lt ?_ ?_ compact mem bound
  · intro x hx
    obtain ⟨_,rep,i⟩ := count x hx
    have j := h.joint (sol x hx)
    exact ⟨j.positive,j.index_pos rep lt i⟩
  · intro x hx
    obtain ⟨_,rep,i⟩ := count x hx
    exact h.cut (sol x hx) rep i

/-- Compactness is needed only in a one-sided neighborhood of the classified
fiber. Continuity of the spectral value follows within the solution graph. -/
theorem sublinear_strip [T2Space Z] (B : Global.Path Z) (A : Global.Anchor B)
    (q : Global.Segment → ℝ) (c : Continuous q)
    (edge : ∀ s, q s = 1 → B.sol s ⊆ B.opt s)
    {δ : ℝ} (p : 0 < δ)
    (compact : IsCompact {x ∈ Secant.familyGraph B.sol | q x.1 ∈ Icc (1-δ) 1}) :
    ∃ ε > 0, ∀ t, 1 - ε < q t → q t ≤ 1 → B.sol t = B.opt t := by
  refine Global.sublinear_strip B A q ?_
  intro s z hs hq l
  let u := fun i => (s i,z i)
  have ev : ∀ᶠ i in atTop, u i ∈ {x ∈ Secant.familyGraph B.sol | q x.1 ∈ Icc (1-δ) 1} := by
    filter_upwards [l.eventually (lt_mem_nhds (sub_lt_self 1 p))] with i hi
    exact ⟨hs i,le_of_lt hi,hq i⟩
  obtain ⟨⟨t,x⟩,hx,φ,m,lim⟩ := compact.tendsto_subseq' ev.frequently
  have e : q t = 1 :=
    tendsto_nhds_unique (((c.comp continuous_fst).tendsto (t,x)).comp lim) (l.comp m.tendsto_atTop)
  have sol : x ∈ B.sol t := hx.1
  refine ⟨t,x,φ,Global.extremizer_morse B t (edge t e sol),m,?_⟩
  exact (B.continuity t x sol).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨lim,Eventually.of_forall fun i => hs (φ i)⟩)

end GlobalStrip

/-! ## Passing from the original cylindrical equations to the edge scale -/

section Scaling

theorem conv_origin {k F : ℝ → ℝ} {C : ℝ}
    (hg : Integrable (residual k)) (hi : Integrable F) (m : Measurable F)
    (b : ∀ x, ‖F x‖ ≤ C) (tail : Tendsto F atBot (𝓝 0)) :
    Tendsto (conv k F) atBot (𝓝 (∫ t, F t)) := by
  let f := fun x => F (-x)
  have i : Integrable f := hi.comp_neg
  have a : Measurable f := m.comp measurable_neg
  have p : Tendsto (fun t : ℝ => prim f (-t)) atBot (𝓝 (∫ x, f x)) := by
    simp only [prim,← integral_indicator measurableSet_Iio]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun t => (a.indicator measurableSet_Iio).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun x => norm_indicator_le_norm_self _ _)
      i.norm (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-x)] with t ht
    exact (indicator_of_mem (mem_Iio.mpr (by linarith : x < -t)) f).symm
  have r : Tendsto (fun t : ℝ => revConv (residual k) f (-t)) atBot (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun t z => residual k z * f (-t+z)) (f := fun _ => (0:ℝ)) (l := atBot)
      (fun z => ‖residual k z‖ * C)
      (Eventually.of_forall fun x => hg.aestronglyMeasurable.mul
        (a.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ae_of_all _ fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))
      (hg.norm.mul_const _) (ae_of_all _ fun z => by
        simpa [f,sub_eq_add_neg,add_comm] using
          (tail.comp (tendsto_atBot_add_const_right _ (-z) tendsto_id)).const_mul (residual k z))
    simpa [revConv] using h
  have z := p.add r
  rw [add_zero,show (∫ x, f x) = ∫ x, F x from integral_neg_eq_self F volume] at z
  refine z.congr' (Eventually.of_forall fun t => ?_)
  rw [← (reverse_split k hg i a (fun _ => b _) (-t)).2]
  simp [revConv,conv,f,sub_eq_add_neg,add_comm]

def rescale (c h : ℝ) (u : ℝ → ℝ) (t : ℝ) := u (t+h) / c

theorem rescaled_profile {p c : ℝ} {u : ℝ → ℝ} (d : Profile p u) (pc : 0 < c) (h : ℝ) :
    Profile p (rescale c h u) := by
  let F := fun t => u t ^ p
  have e : (fun t => rescale c h u t ^ p) = fun t => F (t+h) / c^p :=
    funext fun _ => Real.div_rpow (d.pos _).le pc.le p
  refine ⟨d.exponent,fun t => div_pos (d.pos _) pc,?_,?_,?_,?_⟩
  · unfold rescale
    exact (d.diff.comp (show Differentiable ℝ (fun t => t+h) by fun_prop)).div_const _
  · simpa using! (d.left.comp (tendsto_atBot_add_const_right _ h tendsto_id)).div_const c
  · obtain ⟨M,b⟩ := d.bound
    refine ⟨M/‖c‖,fun t => ?_⟩
    rw [rescale,norm_div]
    exact div_le_div_of_nonneg_right (b _) (norm_nonneg _)
  · rw [e]
    have z (t : ℝ) : HasDerivAt (fun t => F (t+h) / c^p) (deriv F (t+h) / c^p) t := by
      simpa [Function.comp_def,F] using
        (((d.source.diff (t+h)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const h)).div_const (c^p))
    refine ⟨fun t => div_nonneg (d.source.nonneg _) (rpow_pos_of_pos pc _).le,
      (d.source.integ.comp_add_right h).div_const _,fun t => (z t).differentiableAt,?_,?_⟩
    · rw [show deriv (fun t => F (t+h) / c^p) = fun t => deriv F (t+h)/c^p from funext fun t => (z t).deriv]
      exact (d.source.variation.comp_add_right h).div_const _
    · simpa [F] using
        (d.source.left.comp (tendsto_atBot_add_const_right _ h tendsto_id)).div_const (c^p)

end Scaling

theorem rescale_row {G u v : ℝ → ℝ} {ω P c d : ℝ} (pc : 0 < c)
    (pu : ∀ t, 0 < u t) (eq : ∀ t, v t = ω * ∫ s, G (t-s) * u s ^ P) (h t : ℝ) :
    rescale d h v t = (ω * c^P / d) * ∫ s, G (t-s) * rescale c h u s ^ P := by
  rw [rescale,eq]
  conv_lhs => rw [← integral_add_right_eq_self _ h]
  simp only [add_sub_add_right_eq_sub,rescale,Real.div_rpow (pu _).le pc.le,
    ← mul_div_assoc, integral_div]
  have p := (rpow_pos_of_pos pc P).ne'
  rw [div_mul_eq_mul_div,div_right_comm _ d, mul_assoc ω (c ^ P),mul_div_assoc ω _ (c ^ P),mul_div_cancel_left₀ _ p]

/-- One unscaled pair. The bounds at the origin refer to its physical radial
representatives. There is no prescribed scaling or prescribed mass. -/
structure Cylinder (n : ℕ) (α ω : ℝ) where
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  hw : 0 < ω
  a : ℝ
  b : ℝ
  P : ℝ
  Q : ℝ
  ha : 0 < a
  hb : 0 < b
  ab : a+b = (n:ℝ)-α
  hP : a*(P+1) = n
  hQ : b*(Q+1) = n
  u : ℝ → ℝ
  v : ℝ → ℝ
  sol : Sol n α a b ω P Q u v
  U : ℝ
  pU : 0 < U
  origin : Tendsto (fun t => exp (-a*t) * u t) atBot (𝓝 U)
  vmax : ∃ C > 0, ∀ t, v t ≤ C * exp (b*t)

namespace Cylinder

variable {n : ℕ} {α ω : ℝ} (d : Cylinder n α ω)

def ε := d.a*(d.Q+1)
def c := (d.ε / ω) ^ (1 / (d.P*d.Q - 1))
def shift := log (d.c / d.U) / d.a
def x := rescale d.c d.shift d.u
def y := rescale (d.c ^ d.P) d.shift d.v
def w (t : ℝ) := exp (-d.a*t) * d.x t
def B (t : ℝ) := exp (d.a*t) * d.y t
def S (t : ℝ) := exp (-d.ε*t) * d.B t ^ d.Q

theorem p : 0 < d.P := d.sol.hu.exponent
theorem q : 0 < d.Q := d.sol.hv.exponent

theorem relation : ((n:ℝ)-α)*d.Q - d.ε = α := by
  unfold ε
  linear_combination -(d.Q+1)*d.ab + d.hQ

theorem pq : 1 < d.P*d.Q := by
  have h : d.b*d.Q-d.a = α := by linear_combination d.hQ - d.ab
  have k : d.a*d.P-d.b = α := by linear_combination d.hP - d.ab
  apply lt_of_mul_lt_mul_left _ d.ha.le
  nlinarith [mul_pos d.hp d.q,congrArg (· * d.Q) k,d.hp]

theorem pe : 0 < d.ε := mul_pos d.ha (add_pos d.q zero_lt_one)
theorem pc : 0 < d.c := rpow_pos_of_pos (div_pos d.pe d.hw) _
theorem hx : Profile d.P d.x := rescaled_profile d.sol.hu d.pc _
theorem hy : Profile d.Q d.y := rescaled_profile d.sol.hv (rpow_pos_of_pos d.pc _) _

theorem scale : ω * (d.c ^ d.P) ^ d.Q / d.c = d.ε := by
  have e : d.c ^ (d.P*d.Q - 1) = d.ε / ω := by
    unfold c
    rw [← Real.rpow_mul (div_pos d.pe d.hw).le,one_div,
      inv_mul_cancel₀ (sub_pos.mpr d.pq).ne',rpow_one]
  rw [← Real.rpow_mul d.pc.le,mul_div_assoc,← Real.rpow_sub_one d.pc.ne',e,
    mul_div_cancel₀ _ d.hw.ne']

theorem left (t) :
    d.x t = d.ε * ∫ s, seriesLag n α d.b d.a (t-s) * d.y s ^ d.Q := by
  rw [x,rescale_row (rpow_pos_of_pos d.pc _) d.sol.hv.pos d.sol.left,d.scale]
  rfl

theorem right (t) :
    d.y t = ω * ∫ s, seriesLag n α d.a d.b (t-s) * d.x s ^ d.P := by
  rw [y,rescale_row d.pc d.sol.hu.pos d.sol.right,mul_div_cancel_right₀ _
    (rpow_pos_of_pos d.pc d.P).ne']
  rfl

theorem pw (t) : 0 < d.w t := mul_pos (exp_pos _) (d.hx.pos _)
theorem pB (t) : 0 < d.B t := mul_pos (exp_pos _) (d.hy.pos _)

theorem original (t) : d.w t = exp (-d.a*(t+d.shift)) * d.u (t+d.shift) / d.U := by
  have eq : exp (d.a*d.shift) = d.c/d.U := by
    rw [shift,mul_div_cancel₀ _ d.ha.ne',exp_log (div_pos d.pc d.pU)]
  rw [w,x,rescale,mul_add,neg_mul d.a d.shift,exp_add,exp_neg,eq]
  have := d.pU
  have := d.pc
  field_simp

theorem unit : Tendsto d.w atBot (𝓝 1) := by
  have h := (d.origin.comp (tendsto_atBot_add_const_right _ d.shift tendsto_id)).div_const d.U
  rw [div_self d.pU.ne'] at h
  exact h.congr fun t => (d.original t).symm

theorem anti : Antitone d.w := by
  intro t s h
  rcases h.eq_or_lt with e | e
  · rw [e]
  rw [d.original,d.original]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (d.sol.du _ _ (add_lt_add_left e d.shift)) (exp_pos _).le).trans_eq ?_) d.pU.le
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

theorem upper (t) : d.w t ≤ 1 :=
  le_of_tendsto_of_tendsto tendsto_const_nhds d.unit
    ((eventually_le_atBot t).mono fun _ le => d.anti le)

end Cylinder

namespace Cylinder
variable {n : ℕ} {α ω : ℝ} (d : Cylinder n α ω)

theorem se (t : ℝ) : d.S t = exp (-d.a*t) * d.y t ^ d.Q := by
  rw [S,B,Real.mul_rpow (exp_pos _).le (d.hy.pos _).le,← exp_mul,←mul_assoc,←exp_add,
    show -d.ε*t + d.a*t*d.Q = -d.a*t by unfold ε; ring]

theorem re (t : ℝ) :
    exp ((n:ℝ)*t) * (ω * d.w t ^ d.P) = ω * (exp (d.a*t) * d.x t ^ d.P) := by
  rw [w,Real.mul_rpow (exp_pos _).le (d.hx.pos _).le,←exp_mul,
    mul_left_comm _ ω,←mul_assoc (exp _),←exp_add,
    show (n:ℝ)*t + -d.a*t*d.P = d.a*t by linear_combination -t*d.hP]

theorem equation (t) : d.w t =
    d.ε * conv (seriesLag n α ((n:ℝ)-α) 0) d.S t := by
  rw [w,d.left,mul_left_comm,conv,←integral_const_mul (r := exp _)]
  congr 1
  conv_lhs => rw [← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [sub_sub_cancel,(Shells.tilt d.ab z).1,d.se]
  rw [←mul_assoc,←mul_assoc,←exp_add,
    show -d.a*t + d.a*z = -d.a*(t-z) by ring]
  ring

theorem potential : d.B = revConv (seriesLag n α ((n:ℝ)-α) 0)
    (fun t => exp ((n:ℝ)*t) * (ω * d.w t ^ d.P)) := by
  ext t
  rw [B,d.right,revConv,←integral_const_mul,←integral_const_mul]
  conv_lhs => rw [← integral_add_left_eq_self _ t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [show t-(t+z) = -z by ring,(Shells.tilt d.ab z).2,d.re]
  rw [mul_add,exp_add]
  ring

theorem bound :
    ∃ M > 0, ∀ t, ‖d.S t‖ ≤ M * shape α d.a t := by
  obtain ⟨C,pc,h⟩ := d.vmax
  obtain ⟨D,b⟩ := d.hy.bound
  have pD : 0 < D := (d.hy.pos 0).trans_le ((le_abs_self _).trans (b _))
  let E := C * exp (d.b*d.shift) / d.c ^ d.P
  have pe : 0 < E := div_pos (mul_pos pc (exp_pos _)) (rpow_pos_of_pos d.pc _)
  refine ⟨max (E^d.Q) (D^d.Q),lt_of_lt_of_le (rpow_pos_of_pos pe _) (le_max_left _ _),?_⟩
  intro t
  rw [d.se,Real.norm_of_nonneg (mul_pos (exp_pos _) (rpow_pos_of_pos (d.hy.pos _) _)).le,shape]
  rcases le_total t 0 with l | l
  · have a : d.y t ≤ E * exp (d.b*t) := by
      refine (div_le_div_of_nonneg_right (h (t+d.shift)) (rpow_pos_of_pos d.pc d.P).le).trans_eq ?_
      rw [mul_add,exp_add]
      unfold E
      ring
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (d.hy.pos t).le a d.q.le)
      (exp_pos _).le).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    rw [Real.mul_rpow pe.le (exp_pos _).le,←exp_mul,mul_left_comm,←exp_add,min_eq_left l,
      max_eq_right l,mul_zero,sub_zero,
      show -d.a*t+d.b*t*d.Q = α*t by linear_combination t*d.hQ - t*d.ab]
  · rw [min_eq_right l,max_eq_left l,mul_zero,zero_sub,neg_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow (d.hy.pos t).le
      ((le_abs_self _).trans (b _)) d.q.le).trans (le_max_right _ _)) (exp_pos _).le

theorem normalized : d.ε * (∫ t, d.S t) = 1 := by
  have m : Measurable d.S := by
    simp_rw [show d.S = _ from funext d.se]
    exact Measurable.mul (by fun_prop) (d.hy.diff.continuous.measurable.pow_const _)
  obtain ⟨C,p,b⟩ := d.bound
  have i := ((shape_integrable d.hp d.ha).const_mul C).mono' m.aestronglyMeasurable
    (ae_of_all _ b)
  have l : Tendsto d.S atBot (𝓝 0) := by
    refine squeeze_zero_norm b ?_
    have t := tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot d.hp)
    refine (show Tendsto (fun x => C * exp (α*x)) atBot (𝓝 0) by simpa using t.const_mul C).congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simp [shape,min_eq_left hx,max_eq_right hx]
  have z := conv_origin (series_error d.hp d.ho (sub_pos.mpr (lt_min_iff.mp d.ho).2)).1 i m
    (fun x => (b x).trans (mul_le_of_le_one_right p.le (shape_le d.hp.le d.ha.le x))) l
  exact tendsto_nhds_unique ((z.const_mul d.ε).congr fun t => (d.equation t).symm) d.unit

end Cylinder

namespace Cylinder
variable {n : ℕ} {α ω : ℝ}

def endpoint (n : ℕ) (α : ℝ) := α/((n:ℝ)-α)

theorem critical (d : Cylinder n α ω) :
    ((n:ℝ)-α) * (endpoint n α+1) = n := by
  have p := sub_pos.mpr (lt_min_iff.mp d.ho).2
  rw [endpoint,mul_add,mul_div_cancel₀ _ p.ne']
  ring

variable (z : ℕ → Cylinder n α ω) (l : Tendsto (fun j => (z j).P) atTop atTop)

include l in
theorem small_a : Tendsto (fun j => (z j).a) atTop (𝓝 0) := by
  have t := (tendsto_atTop_add_const_right _ 1 l).inv_tendsto_atTop
  have r := t.const_mul (n:ℝ)
  rw [mul_zero] at r
  refine r.congr fun i => ?_
  dsimp
  rw [← div_eq_mul_inv, div_eq_iff (add_pos (z i).p zero_lt_one).ne',(z i).hP]

include l in
theorem limit_q : Tendsto (fun j => (z j).Q) atTop (𝓝 (endpoint n α)) := by
  have p := sub_pos.mpr (lt_min_iff.mp (z 0).ho).2
  have t := (small_a z l).const_sub ((n:ℝ)-α)
  rw [sub_zero] at t
  have r := ((tendsto_const_nhds (x := (n:ℝ))).div t p.ne').sub_const 1
  rw [show (n:ℝ)/((n:ℝ)-α)-1 = endpoint n α by
    rw [sub_eq_iff_eq_add,div_eq_iff p.ne',mul_comm,critical (z 0)]] at r
  refine r.congr fun i => ?_
  dsimp
  rw [← (z i).ab,add_sub_cancel_left,sub_eq_iff_eq_add, div_eq_iff (z i).hb.ne',mul_comm,
    (z i).hQ]

include l in
theorem small_eps : Tendsto (fun j => (z j).ε) atTop (𝓝 0) := by
  simpa only [zero_mul,ε] using (small_a z l).mul ((limit_q z l).add_const 1)

include l in
theorem scale_limit :
    Tendsto (fun j => (z j).P*(z j).ε) atTop (𝓝 ((n:ℝ)*(endpoint n α + 1))) := by
  have t := (((limit_q z l).add_const 1).const_mul (n:ℝ)).sub (small_eps z l)
  rw [sub_zero] at t
  refine t.congr fun i => ?_
  dsimp [ε]
  linear_combination -((z i).Q+1)*(z i).hP

def shells : Shells n α (endpoint n α) ω where
  hp := (z 0).hp
  ho := (z 0).ho
  hq := div_pos (z 0).hp (sub_pos.mpr (lt_min_iff.mp (z 0).ho).2)
  hω := (z 0).hw
  crit := (z 0).critical
  P j := (z j).P
  Q j := (z j).Q
  ε j := (z j).ε
  w j := (z j).w
  B j := (z j).B
  pp j := (z j).p
  pq j := (z j).q
  pe j := (z j).pe
  pw j := (z j).pw
  upper j := (z j).upper
  anti j := (z j).anti
  mw j := (z j).anti.measurable
  mb j := Measurable.mul (by fun_prop) (z j).hy.diff.continuous.measurable
  relation j := (z j).relation
  zero := small_eps z l
  limitQ := limit_q z l
  scale := scale_limit z l
  potential j := (z j).potential
  origin j := (z j).normalized
  equation j := (z j).equation

theorem regular : (shells z l).Regular := by
  constructor
  intro i
  let d := z i
  have u : (shells z l).u d.a i = d.x := by
    ext t
    change exp (d.a*t)*(exp (-d.a*t)*d.x t) = _
    rw [neg_mul,exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']
  have v : (shells z l).v d.a i = d.y := by
    ext t
    change exp (-d.a*t)*(exp (d.a*t)*d.y t) = _
    rw [neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
  exact ⟨d.a,d.b,d.ha,d.hb,d.ab,d.hP,d.hQ,u.symm ▸ d.hx,v.symm ▸ d.hy⟩

end Cylinder

namespace Cylinder

variable {n : ℕ} {α ω : ℝ} (d : Cylinder n α ω)

/-- Original cylindrical kernel including the angular volume. -/
def system : TailsAndChart.Cylinder :=
  ⟨d.a,d.b,d.P,d.Q,fun z => ω * seriesLag n α d.b d.a z⟩

def m (M : ℝ) := √(ω*M / d.c ^ (d.P+1))

theorem mpos {M : ℝ} (p : 0 < M) : 0 < d.m M :=
  Real.sqrt_pos.mpr (div_pos (mul_pos d.hw p) (rpow_pos_of_pos d.pc _))

theorem msq {M : ℝ} (p : 0 < M) : d.m M ^ 2 = ω*M / d.c ^ (d.P+1) :=
  Real.sq_sqrt (div_pos (mul_pos d.hw p) (rpow_pos_of_pos d.pc _)).le

theorem msq' {M : ℝ} (p : 0 < M) : d.m M ^ 2 = d.ε*M / (d.c^d.P)^(d.Q+1) := by
  rw [d.msq p,←d.scale,Real.rpow_add_one d.pc.ne',Real.rpow_add_one
    (rpow_pos_of_pos d.pc _).ne']
  have := d.pc
  have := rpow_pos_of_pos d.pc d.P
  have := rpow_pos_of_pos (rpow_pos_of_pos d.pc d.P) d.Q
  field_simp

theorem left_square {M : ℝ} (p : 0 < M) (t : ℝ) :
    (√(exp ((n:ℝ)*t) * (ω * d.w t ^ d.P) / d.w t) * d.w t / d.m M)^2 =
      d.u (t+d.shift) ^ (d.P+1) / M := by
  have pw := d.pw t
  have pc := d.pc
  have hw := d.hw
  have pp := rpow_pos_of_pos pc (d.P+1)
  have r : exp ((n:ℝ)*t) * (ω * d.w t ^ d.P) * d.w t =
      ω * (d.u (t+d.shift) ^ (d.P+1) / d.c ^ (d.P+1)) := by
    rw [d.re,←Real.div_rpow (d.sol.hu.pos _).le pc.le]
    change _ = ω * d.x t ^ (d.P+1)
    rw [Real.rpow_add_one (d.hx.pos t).ne']
    change ω * (exp (d.a*t) * d.x t ^ d.P) * (exp (-d.a*t) * d.x t) =
      ω * (d.x t ^ d.P * d.x t)
    rw [neg_mul,exp_neg]
    field_simp
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),d.msq p, div_mul_eq_mul_div, sq (d.w t),
    ←mul_assoc,r]
  field_simp

theorem right_square {M : ℝ} (p : 0 < M) (t : ℝ) :
    (√d.ε * (exp (-d.ε / 2 * t) * d.B t ^ ((d.Q-1)/2)) * d.B t / d.m M)^2 =
      d.v (t+d.shift) ^ (d.Q+1) / M := by
  have pb := d.pB t
  have pe := d.pe
  have pc := rpow_pos_of_pos d.pc d.P
  have pp := rpow_pos_of_pos pc (d.Q+1)
  have r : d.S t * d.B t = d.v (t+d.shift) ^ (d.Q+1) / (d.c^d.P) ^ (d.Q+1) := by
    rw [d.se,←Real.div_rpow (d.sol.hv.pos _).le pc.le]
    change _ = d.y t ^ (d.Q+1)
    rw [Real.rpow_add_one (d.hy.pos t).ne',B,neg_mul,exp_neg]
    field_simp
  have e : (exp (-d.ε / 2 * t) * d.B t ^ ((d.Q-1)/2))^2 * d.B t^2 =
      d.S t * d.B t := by
    rw [mul_pow,←exp_nat_mul,←rpow_mul_natCast pb.le,Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero, show (2:ℝ)*(-d.ε/2*t) = -d.ε*t by ring,
      Real.rpow_sub_one pb.ne',S]
    field_simp
  rw [div_pow,mul_pow,mul_pow (√d.ε),Real.sq_sqrt pe.le,mul_assoc,e,r,d.msq' p]
  field_simp

theorem product (t s : ℝ) :
    d.w t * d.B s =
      d.u (t+d.shift) * d.v (s+d.shift) / (exp (d.a*(t-s))*d.c^(d.P+1)) := by
  rw [w,B,x,y,rescale,rescale,neg_mul,exp_neg,mul_sub,exp_sub,Real.rpow_add_one d.pc.ne']
  have := d.pc
  have := rpow_pos_of_pos d.pc d.P
  field_simp

theorem kernel {D : Global.RadialData} (R : TailsAndChart.RadialLaw D d.system (d.u,d.v))
    (t s : ℝ) (ne : t ≠ s) :
    D.K (exp (t+d.shift)) (exp (s+d.shift)) =
      d.m R.M ^ 2 * seriesLag n α ((n:ℝ)-α) 0 (t-s) / (d.w t * d.B s) := by
  rw [R.kernel _ _ (fun e => ne (add_right_cancel e)),d.product,d.msq R.pos,add_sub_add_right_eq_sub]
  simp only [system,(Shells.tilt d.ab (t-s)).1]
  have := d.sol.hu.pos (t+d.shift)
  have := d.sol.hv.pos (s+d.shift)
  have := rpow_pos_of_pos d.pc (d.P+1)
  field_simp

end Cylinder

theorem marginal {u v : ℝ → ℝ} {P M σ : ℝ} (pu : ∀ t, 0 < u t) (p : 0 < M)
    (e : ∀ t, (v t)^2 = u (t+σ)^(P+1) / M) :
    TailsAndChart.firstMarginal u P M = radial v (offset σ) := by
  let h := fun t => √(u t ^ (P+1) / M)
  have eq : TailsAndChart.firstMarginal u P M = radial h := by
    have a : (fun t => ENNReal.ofReal (h t ^ 2)) =
        fun t => ENNReal.ofReal (u t ^ (P+1) / M) := by
      ext t
      rw [show h t = _ from rfl,Real.sq_sqrt (div_pos (rpow_pos_of_pos (pu _) _) p).le]
    rw [radial,a]
    rfl
  rw [eq,radial_translate h σ,radial,radial]
  congr 2
  ext t
  unfold h
  rw [Real.sq_sqrt (div_pos (rpow_pos_of_pos (pu _) _) p).le,e]

namespace Cylinder
variable {n : ℕ} {α ω : ℝ} (z : ℕ → Cylinder n α ω)
    (l : Tendsto (fun j => (z j).P) atTop atTop)
    (D : ℕ → Global.RadialData)
    (R : ∀ j, TailsAndChart.RadialLaw (D j) (z j).system ((z j).u,(z j).v))

/-- The finite laws are the original radial laws in the translated coordinate.
The normalization has no effect on the finite spectral data. -/
def laws (morse : ∀ j, (z j).P * (z j).Q * (D j).second = 1) :
    (shells z l).Laws (fun j => (z j).P * (z j).Q * (D j).third) where
  D := D
  m j := (z j).m (R j).M
  coord j := offset (z j).shift
  left j := (R j).left.trans (marginal (z j).sol.hu.pos (R j).pos
    ((z j).left_square (R j).pos))
  right j := (R j).right.trans (marginal (z j).sol.hv.pos (R j).pos
    ((z j).right_square (R j).pos))
  mass j := (z j).mpos (R j).pos
  kernel j := (z j).kernel (R j)
  morse := morse
  value _ := rfl

end Cylinder

/-- Convert the regularity obtained in the radial chart into the source
regularity used by the cut identity. -/
theorem profile_of_regular {p : ℝ} {u : ℝ → ℝ} (h : TailsAndChart.Regular p u) (hp : 0 < p) :
    Profile p u := by
  have l := (h.ends hp).1
  refine ⟨hp,h.pos,h.diff,l,h.bdd,fun t => (rpow_pos_of_pos (h.pos t) _).le,
    h.source,h.power_diff p,h.deriv,?_⟩
  simpa only [Function.comp_def,Real.zero_rpow hp.ne'] using
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp l

namespace Cylinder

variable {n : ℕ} {α ω : ℝ} (z : ℕ → Cylinder n α ω)
    (l : Tendsto (fun j => (z j).P) atTop atTop)
    (D : ℕ → Global.RadialData)
    (R : ∀ j, TailsAndChart.RadialLaw (D j) (z j).system ((z j).u,(z j).v))

include l R in
theorem edge (morse : ∀ j, (z j).P * (z j).Q * (D j).second = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (EdgeLimit (fun i => (z (φ i)).P * (z (φ i)).Q * (D (φ i)).third)) :=
  extraction (laws z l D R morse) (regular z l)

include l R in
theorem edge_of_variation
    (variation : ∀ j, (z j).P * (z j).Q * (D j).second ≤ 1)
    (dilation : ∀ j, ∃ f : Riesz.L2 (D j).μ, f ≠ 0 ∧
      f = ((z j).P * (z j).Q) • (D j).C (((D j).C†) f)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (EdgeLimit (fun i => (z (φ i)).P * (z (φ i)).Q * (D (φ i)).third)) :=
  edge z l D R fun j => (MorseCompactness.extremizer_morse_exact (D j) (z j).p (z j).q
    (z j).pq (variation j) (dilation j)).1

end Cylinder

/-- Orient each endpoint so the diverging exponent comes first. Each
member is at its original scale, and its radial law uses the original mass. -/
structure Oriented (n : ℕ) (α ω : ℝ) (g : ℕ → ℝ) where
  z : ℕ → Cylinder n α ω
  D : ℕ → Global.RadialData
  diverges : Tendsto (fun i => (z i).P) atTop atTop
  law : ∀ i, TailsAndChart.RadialLaw (D i) (z i).system ((z i).u,(z i).v)
  variation : ∀ i, (z i).P * (z i).Q * (D i).second ≤ 1
  dilation : ∀ i, ∃ f : Riesz.L2 (D i).μ, f ≠ 0 ∧
    f = ((z i).P * (z i).Q) • (D i).C (((D i).C†) f)
  value : ∀ i, g i = (z i).P * (z i).Q * (D i).third

theorem Oriented.edge {n : ℕ} {α ω : ℝ} {g : ℕ → ℝ} (d : Oriented n α ω g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (g ∘ φ)) := by
  obtain ⟨φ,p,h⟩ := Cylinder.edge_of_variation d.z d.diverges d.D d.law d.variation d.dilation
  exact ⟨φ,p,by rw [funext d.value]; exact h⟩

theorem uniform_radial_gap_of_cylinders {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {P Q lam : ℝ → ℝ} {n : ℕ} {α ω : ℝ}
    (patch : ∀ c ∈ Ioo (0:ℝ) 1, Nonempty (Patch Z P Q lam c))
    (ends : ∀ u : ℕ → ℝ, (∀ i, u i ∈ Ioo (0:ℝ) 1) →
      (Tendsto u atTop (𝓝 0) ∨ Tendsto u atTop (𝓝 1)) →
      Nonempty (Oriented n α ω (fun i => P (u i)*Q (u i)*lam (u i)))) :
    sSup ((fun c => P c * Q c * lam c) '' Ioo 0 1) < 1 :=
  LeftEdge.uniform_gap P Q lam (fun c hc => (patch c hc).some.interior.1.continuousWithinAt)
    (fun c hc => (patch c hc).some.interior.2)
    (fun u h l => (ends u h l).some.edge)

/-! ## Identification of the angular integral with the series

The normalized spherical mean and the positive series solve the same radial
flux equation. The weighted Wronskian vanishes at zero, including in dimension one.
-/

namespace Angular
open Riesz
variable {n : ℕ} {α t : ℝ}

structure Equation (N : ℕ) (α : ℝ) (u v : ℝ → ℝ) : Prop where
  init : u 0 = 1
  zero : v 0 = 0
  du : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt u (v x) x
  flux : ∀ x ∈ Ico (0:ℝ) 1, HasDerivAt (fun y => y^N * v y)
    (x^N * (2-α) * (((N:ℝ)+1-α)*u x + 2*x*v x) / (1-x^2)) x

private theorem constant {f : ℝ → ℝ} (h : 0 < t)
    (c : ContinuousOn f (Icc 0 t)) (d : ∀ x ∈ Ioo (0:ℝ) t, HasDerivAt f 0 x) :
    f t = f 0 := by
  have e : ∀ x ∈ interior (Icc (0:ℝ) t), HasDerivAt f 0 x := by rwa [interior_Icc]
  have k : DifferentiableOn ℝ f (interior (Icc (0:ℝ) t)) :=
    fun x hx => (e x hx).differentiableAt.differentiableWithinAt
  have a := left_mem_Icc.mpr h.le
  have b := right_mem_Icc.mpr h.le
  exact le_antisymm ((antitoneOn_of_deriv_nonpos (convex_Icc _ _) c k
    (fun x hx => (e x hx).deriv.le)) a b h.le)
    ((monotoneOn_of_deriv_nonneg (convex_Icc _ _) c k
    (fun x hx => (e x hx).deriv.ge)) a b h.le)

theorem Equation.unique {u v f g : ℝ → ℝ}
    (p : Equation n α u v) (q : Equation n α f g)
    (pos : ∀ x ∈ Ico (0:ℝ) 1, 0 < u x) (ht : t ∈ Ioo (0:ℝ) 1) :
    f t = u t := by
  let W := fun x => (1-x^2)^(2-α) * (u x * (x^n*g x) - f x * (x^n*v x))
  have w (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : HasDerivAt W 0 x := by
    have h : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have a := (((hasDerivAt_id' x).pow 2).const_sub 1).rpow_const
      (p := 2-α) (Or.inl h.ne')
    have r := ((p.du x hx).fun_mul (q.flux x hx)).sub
      ((q.du x hx).fun_mul (p.flux x hx))
    refine (a.fun_mul r).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,Pi.sub_apply,Pi.pow_apply]
    rw [Real.rpow_sub_one h.ne']
    field_simp
    ring
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) : x ∈ Ico (0:ℝ) 1 := ⟨hx.1,hx.2.trans_lt ht.2⟩
  have a := constant (f := fun x => f x / u x) ht.1
    (fun x hx => ((q.du x (hh x hx)).div (p.du x (hh x hx))
      (pos x (hh x hx)).ne').continuousAt.continuousWithinAt)
  have e (x : ℝ) (hx : x ∈ Ioo (0:ℝ) t) : HasDerivAt (fun x => f x / u x) 0 x := by
    have i := hh _ (Ioo_subset_Icc_self hx)
    have z : W x = W 0 := constant hx.1
      (fun y hy => (w y ⟨hy.1,hy.2.trans_lt i.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => w y ⟨hy.1.le,hy.2.trans i.2⟩)
    have j : 0 < 1-x^2 := by nlinarith [i.1,i.2]
    simp only [W,p.zero,q.zero,mul_zero,sub_self] at z
    have k := (mul_eq_zero.mp z).resolve_left (rpow_pos_of_pos j _).ne'
    refine ((q.du x i).div (p.du x i) (pos x i).ne').congr_deriv ?_
    apply (div_eq_zero_iff.mpr ∘ Or.inl)
    exact (mul_eq_zero.mp (show x^n * (g x * u x - f x * v x) = 0 by
      linear_combination k)).resolve_left (pow_pos hx.1 _).ne'
  have r := a e
  rw [p.init,q.init,div_one,div_eq_one_iff_eq (pos t ⟨ht.1.le,ht.2⟩).ne'] at r
  exact r


private theorem recurrence (hn : 0 < (n:ℝ)) (α : ℝ) (j : ℕ) :
    a_j n α (j+1) * (2*(j:ℝ)+2) * (2*j+n) =
      a_j n α j * (2*j+n-α) * (2*j+(2-α)) := by
  have p : 0 < (ascPochhammer ℝ j).eval ((n:ℝ)/2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (by positivity)
  simp only [a_j,ascPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos j)
  field_simp
  ring

private theorem major_sum {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    Summable (fun j : ℕ => (2*(j:ℝ)+2)*(2*j+k+1)*r^j) := by
  have h : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.1.le]; exact hr.2
  have a := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have b := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have c := summable_geometric_of_norm_lt_one h
  refine ((a.mul_left 4).add ((b.mul_left (2*(k:ℝ)+6)).add (c.mul_left (2*(k:ℝ)+2)))).congr ?_
  intro j
  ring

/-- One estimate covers the derivative series and the derivative of the flux. -/
private theorem differentiated (ha : 0 < α) (ho : α < min 2 (n:ℝ)) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (k : ℕ) {w : ℕ → ℝ} (hw : ∀ j : ℕ, w j ∈ Icc (0:ℝ) (2*j+2)) :
    let f := fun (j : ℕ) (y : ℝ) => a_j n α (j+1) * w j * y^(2*j+k+1)
    let g := fun (j : ℕ) (y : ℝ) => a_j n α (j+1) * w j * (2*j+k+1:ℝ) * y^(2*j+k)
    HasDerivAt (fun y => ∑' j, f j y) (∑' j, g j x) x ∧ Summable (fun j => g j x) := by
  intro f g
  obtain ⟨r,xr,hr⟩ := exists_between hx.2
  have pr := hx.1.trans_lt xr
  have b (j : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) :
      ‖g j y‖ ≤ (2*(j:ℝ)+2)*(2*j+k+1)*r^j := by
    have p := (a_mem ha ho.le (j+1)).1
    have z := (hw j).1
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (by positivity),norm_pow]
    refine mul_le_mul (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left z (a_mem ha ho.le _).2).trans (hw j).2) (by positivity)) ?_
      (by positivity) (by positivity)
    have l : ‖y‖ ≤ r := (abs_lt.mpr hy).le
    exact (pow_le_pow_left₀ (norm_nonneg _) l _).trans
      (pow_le_pow_of_le_one pr.le hr.le (by omega))
  have i : x ∈ Ioo (-r) r := ⟨(neg_lt_zero.mpr pr).trans_le hx.1,xr⟩
  have m := major_sum ⟨pr,hr⟩ k
  refine ⟨hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=g) m isOpen_Ioo
    (convex_Ioo _ _).isPreconnected ?_ b (show (0:ℝ) ∈ Ioo (-r) r from
      ⟨neg_lt_zero.mpr pr,pr⟩) ?_ i, .of_norm_bounded m fun j => b j x i⟩
  · intro j y _
    refine (((hasDerivAt_id' y).pow (2*j+k+1)).const_mul _).congr_deriv ?_
    simp [g]
    ring
  · simp [f]

def val (n : ℕ) (α : ℝ) (j : ℕ) (x : ℝ) := a_j n α (j+1) * x^(2*j+1+1)
def vel (n : ℕ) (α : ℝ) (j : ℕ) (x : ℝ) := a_j n α (j+1) * (2*(j:ℝ)+2) * x^(2*j+1)
def acc (N : ℕ) (α : ℝ) (j : ℕ) (x : ℝ) :=
  a_j (N+1) α (j+1) * (2*(j:ℝ)+2) * (2*j+N+1) * x^(2*j+N)

def series (n : ℕ) (α x : ℝ) := (∑' j, val n α j x) + 1
def slope (n : ℕ) (α x : ℝ) := ∑' j, vel n α j x

variable {N : ℕ}

theorem series_sum (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (hx : t ∈ Ico (0:ℝ) 1) :
    Summable (fun j => val n α j t) ∧ omegaSer n α t 1 = series n α t := by
  have r : Summable (term n α t 1) := by
    rcases hx.1.eq_or_lt with l | l
    · rw [←summable_nat_add_iff 1]
      simp [term,←l]
    exact series_summable ha ho.le ⟨l,hx.2⟩
  have e := (hasSum_nat_add_iff' 1).mpr r.hasSum
  have a : (fun j => term n α t 1 (j+1)) = (fun j => val n α j t) := by
    ext j
    simp only [term,val,div_one,show 2*(j+1) = 2*j+1+1 by omega]
  rw [a,Finset.sum_range_one,show term n α t 1 0 = 1 by simp [term]] at e
  refine ⟨e.summable,?_⟩
  rw [omegaSer,one_rpow,one_mul,series,e.tsum_eq,sub_add_cancel]

private theorem series_diff (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (hx : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt (series n α) (slope n α t) t ∧ Summable (fun j => vel n α j t) := by
  obtain ⟨d,s⟩ := differentiated ha ho hx 1 (w := fun _ => 1)
    (fun j => ⟨zero_le_one,by have := Nat.cast_nonneg (α:=ℝ) j; linarith⟩)
  simp only [mul_one,Nat.cast_one,show ∀ x : ℝ, x+1+1 = x+2 from fun x => by ring] at d s
  exact ⟨d.add_const 1,s⟩

private theorem flux_term (α : ℝ)
    (j : ℕ) (x : ℝ) :
    acc N α (j+1) x = x^2 * acc N α j x +
      x^N * (2-α) * (((N:ℝ)+1-α) * val (N+1) α j x + 2*x * vel (N+1) α j x) := by
  have p : 0 < ((N+1:ℕ):ℝ) := by positivity
  have e := recurrence p α (j+1)
  push_cast at e
  simp only [acc,val,vel]
  push_cast
  rw [show 2*(j+1)+N = 2*j+N+2 by omega,add_assoc _ (N:ℝ) 1,e]
  ring

theorem series_equation (ha : 0 < α) (ho : α < min 2 ((N+1:ℕ):ℝ)) :
    Equation N α (series (N+1) α) (slope (N+1) α) := by
  refine ⟨by simp [series,val],by simp [slope,vel],fun _ x => (series_diff ha ho x).1,?_⟩
  intro x hx
  have p : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  obtain ⟨r,s⟩ := differentiated ha ho hx N (w := fun j => 2*(j:ℝ)+2)
    (fun j => ⟨by positivity,le_rfl⟩)
  change HasDerivAt _ (∑' j, acc N α j x) x at r
  change Summable (fun j => acc N α j x) at s
  have e : (fun y => y^N * slope (N+1) α y) = fun y =>
      ∑' j : ℕ, a_j (N+1) α (j+1) * (2*(j:ℝ)+2) * y^(2*j+N+1) := by
    ext y
    rw [slope,← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold vel
    ring
  rw [e]
  refine r.congr_deriv ?_
  have l := (hasSum_nat_add_iff' 1).mpr s.hasSum
  rw [Finset.sum_range_one] at l
  have b := (series_sum ha ho hx).1.hasSum
  have v := (series_diff ha ho hx).2.hasSum
  have a := (s.hasSum.mul_left (x^2)).add
    (((b.mul_left ((N:ℝ)+1-α)).add (v.mul_left (2*x))).mul_left (x^N * (2-α)))
  simp only [flux_term α] at l
  have z := l.unique a
  have h₀ : acc N α 0 x = x^N * (2-α) * ((N:ℝ)+1-α) := by
    have k := recurrence (n:=N+1) (by positivity) α 0
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,mul_zero,zero_add] at k
    rw [acc]
    simp only [Nat.cast_zero,mul_zero,zero_add]
    rw [k]
    simp
    ring
  rw [eq_div_iff p.ne',series,slope]
  rw [h₀] at z
  linear_combination z

/- The following differentiation and flux computation are local versions of
the private polar-angle lemmas in HlsLean.RieszSubharmonic. -/
private def B (m : ℕ) (q t θ : ℝ) := shell m q t θ * (cos θ - t)
private def J (m : ℕ) (q t : ℝ) := ∫ θ in Icc 0 π, B m q t θ
private def C (m : ℕ) (q t θ : ℝ) :=
  -shell m q t θ - 2*q*shell m (q-1) t θ * (cos θ - t)^2
private def flux (m : ℕ) (q t : ℝ) := t^(m+1) * J m q t

variable {t q : ℝ}

private theorem angle_diff {f g : ℝ → ℝ → ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, Continuous (f x))
    (hg : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ θ, ContinuousAt (Function.uncurry g) (x,θ))
    (he : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ θ, HasDerivAt (fun u => f u θ) (g x θ) x) :
    HasDerivAt (fun x => ∫ θ in Icc 0 π, f x θ) (∫ θ in Icc 0 π, g t θ) t := by
  obtain ⟨l, hl, hlt⟩ := exists_between ht.1
  obtain ⟨r, htr, hr⟩ := exists_between ht.2
  have hs : Icc l r ∈ 𝓝 t := Icc_mem_nhds hlt htr
  have sub : Icc l r ⊆ Ioo (-1:ℝ) 1 := fun _ hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  obtain ⟨d,hd⟩ := (isCompact_Icc (a:=l) (b:=r) |>.prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=π))).exists_bound_of_continuousOn
      (f := Function.uncurry g) (fun z hz => (hg _ (sub hz.1) z.2).continuousWithinAt)
  have hgc : Continuous (g t) := continuous_iff_continuousAt.mpr fun θ =>
    (hg t ht θ).comp (f := fun y => (t,y)) (by fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun _ => d) hs ?_ (hf t ht).continuousOn.integrableOn_Icc
    hgc.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [hs] with x hx using (hf x (sub hx)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ x hx using hd (x,θ) ⟨hx,hθ⟩
  · exact ae_of_all _ fun θ x hx => he x (sub hx) θ

private theorem shell_cont (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    ContinuousAt (Function.uncurry (shell m q)) (t,θ) := by
  have h : ContinuousAt (Function.uncurry chord) (t,θ) := by
    unfold Function.uncurry chord
    fun_prop
  exact (show ContinuousAt (fun z : ℝ × ℝ => sin z.2 ^ m) (t,θ) by fun_prop).mul
    (h.rpow_const (Or.inl (chord_pos ht θ).ne'))

private theorem sc (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    Continuous (shell m q t) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (shell_cont m q ht θ).comp (f := fun y => (t,y)) (by fun_prop)

private theorem sd (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun u => shell m q u θ) (-2*q*B m (q-1) t θ) t := by
  have d : HasDerivAt (fun u => chord u θ) (2*t-2*cos θ) t := by
    convert (((hasDerivAt_id' t).const_mul 2).mul_const (cos θ) |>.const_sub 1).add
      ((hasDerivAt_id' t).pow 2) using 1 <;> first | rfl | (simp; ring)
  convert (d.rpow_const (p:=q) (Or.inl (chord_pos ht θ).ne')).const_mul (sin θ ^ m)
    using 1 <;> first | rfl | (unfold B shell; ring)

private theorem jd (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (J m q) (∫ θ in Icc 0 π, C m q t θ) t := by
  apply angle_diff (f := B m q) (g := C m q) ht
  · exact fun _ hx => (sc m q hx).mul (by fun_prop)
  · intro x hx θ
    have h1 := shell_cont m q hx θ
    have h2 := shell_cont m (q-1) hx θ
    have h3 : ContinuousAt (fun z : ℝ × ℝ => (cos z.2 - z.1)^2) (x,θ) := by fun_prop
    exact h1.neg.sub ((continuousAt_const.mul h2).mul h3)
  · intro x hx θ
    convert (sd m q hx θ).mul ((hasDerivAt_id' x).const_sub (cos θ))
      using 1 <;> first | rfl | (unfold C B; ring)

private theorem md (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (meanAngle m q) (-2*q*J m (q-1) t) t := by
  unfold J
  rw [← integral_const_mul]
  apply angle_diff (f := shell m q) (g := fun x θ => -2*q*B m (q-1) x θ) ht
    (fun _ hx => sc m q hx) _ (fun _ hx => sd m q hx)
  intro x hx θ
  have h : ContinuousAt (fun z : ℝ × ℝ => cos z.2 - z.1) (x,θ) := by fun_prop
  exact continuousAt_const.mul ((shell_cont m (q-1) hx θ).mul h)

private theorem divergence (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) (θ : ℝ) :
    HasDerivAt (shell (m+1) q t)
      (((m:ℝ)+1)*B m q t θ + t*C m q t θ -
        t*(-(m:ℝ)-2-2*q)*shell m q t θ) θ := by
  have d : HasDerivAt (chord t) (2*t*sin θ) θ := by
    convert (((hasDerivAt_cos θ).const_mul (2*t)).const_sub 1).add_const (t^2)
      using 1 <;> first | rfl | ring
  convert ((hasDerivAt_sin θ).pow (m+1)).mul
      (d.rpow_const (p := q) (Or.inl (chord_pos ht θ).ne')) using 1 <;> first | rfl | skip
  simp only [B, C, shell, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show chord t θ ^ q = chord t θ ^ (q-1) * chord t θ by
    rw [Real.rpow_sub_one (chord_pos ht θ).ne', div_mul_cancel₀ _ (chord_pos ht θ).ne']]
  unfold chord
  linear_combination -2*t*q*sin θ^m * (1-2*t*cos θ+t^2)^(q-1) * sin_sq_add_cos_sq θ

private theorem flux_deriv (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (flux m q)
      (t^m * (t*(-(m:ℝ)-2-2*q)*meanAngle m q t)) t := by
  have hB : Continuous (B m q t) := (sc m q ht).mul (by fun_prop)
  have hC : Continuous (C m q t) :=
    (sc m q ht).neg.sub ((continuous_const.mul (sc m (q-1) ht)).mul (by fun_prop))
  let d := fun θ => ((m:ℝ)+1)*B m q t θ + t*C m q t θ -
        t*(-(m:ℝ)-2-2*q)*shell m q t θ
  have hd : Continuous d :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).sub
      (continuous_const.mul (sc m q ht))
  have e : (∫ θ in Icc 0 π, d θ) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => divergence m q ht θ)
        (hd.intervalIntegrable _ _)]
    simp [shell]
  have hi : IntegrableOn (fun θ => ((m:ℝ)+1)*B m q t θ + t*C m q t θ) (Icc 0 π) :=
    ((continuous_const.mul hB).add (continuous_const.mul hC)).continuousOn.integrableOn_Icc
  unfold d at e
  rw [integral_sub hi (Integrable.const_mul (sc m q ht).continuousOn.integrableOn_Icc _),
    integral_add (Integrable.const_mul hB.continuousOn.integrableOn_Icc _)
      (Integrable.const_mul hC.continuousOn.integrableOn_Icc _),
    integral_const_mul, integral_const_mul, integral_const_mul] at e
  convert ((hasDerivAt_id' t).pow (m+1)).mul (jd m q ht) using 1 <;> first | rfl | skip
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ, meanAngle, J]
  linear_combination -t^m * e


private theorem chord_relation (m : ℕ) (q : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    (1-t^2) * meanAngle m (q-1) t = meanAngle m q t + 2*t * J m (q-1) t := by
  have hB : Continuous (B m (q-1) t) := (sc m _ ht).mul (by fun_prop)
  rw [meanAngle,meanAngle,J,←integral_const_mul,←integral_const_mul,←integral_add
    (sc m _ ht).continuousOn.integrableOn_Icc (hB.continuousOn.integrableOn_Icc.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [B,shell]
  have h := chord_pos ht θ
  rw [Real.rpow_sub_one h.ne']
  field_simp
  unfold chord
  ring

private theorem angle_zero (m : ℕ) (q : ℝ) : meanAngle m q 0 = meanAngle m 0 0 := by
  simp [meanAngle,shell,chord]

def mean (m : ℕ) (α x : ℝ) :=
  meanAngle m ((α-((m:ℝ)+2))/2) x / meanAngle m 0 0

private def speed (m : ℕ) (α x : ℝ) :=
  (-2*((α-((m:ℝ)+2))/2) * J m ((α-((m:ℝ)+2))/2-1) x) / meanAngle m 0 0

private theorem mean_equation (m : ℕ) (α : ℝ) : Equation (m+1) α (mean m α) (speed m α) := by
  have p := meanAngle_pos m 0 (t:=0) ⟨by norm_num,by norm_num⟩
  let e := (α-((m:ℝ)+2))/2
  have h (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : x ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith [hx.1],hx.2⟩
  refine ⟨?_,?_,fun x hx => (md m e (h x hx)).div_const _,?_⟩
  · rw [mean,angle_zero,div_self p.ne']
  · have i : J m (e-1) 0 = 0 := by
      have k : ∀ θ : ℝ, HasDerivAt (fun y => sin y ^ (m+1) / ((m:ℝ)+1))
          (B m (e-1) 0 θ) θ := by
        intro θ
        refine (((hasDerivAt_sin θ).pow (m+1)).div_const _).congr_deriv ?_
        simp [B,shell,chord]
        field_simp
      have c : Continuous (B m (e-1) 0) :=
        (sc m _ ⟨by norm_num,by norm_num⟩).mul (by fun_prop)
      rw [J,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le pi_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => k θ) (c.intervalIntegrable _ _)]
      simp
    change (-2*e * J m (e-1) 0) / _ = 0
    rw [i,mul_zero,zero_div]
  · intro x hx
    have l := h x hx
    have pos : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have eq : (fun y => y^(m+1) * speed m α y) =
        fun y => -2*e * flux m (e-1) y / meanAngle m 0 0 := by
      ext y
      change y^(m+1) * (-2*e * J m (e-1) y / _) = _
      rw [flux]
      ring
    rw [eq]
    refine (((flux_deriv m (e-1) l).const_mul (-2*e)).div_const _).congr_deriv ?_
    have z := chord_relation m e l
    simp only [mean,speed,Nat.cast_add,Nat.cast_one]
    unfold e at *
    field_simp
    rw [show (α-((m:ℝ)+2)-2)/2 = (α-((m:ℝ)+2))/2-1 by ring]
    linear_combination (x^(m+1)*((m:ℝ)+2-α)*(2-α))*z

theorem polar_series (m : ℕ) (ha : 0 < α) (ho : α < min 2 ((m+2:ℕ):ℝ))
    (ht : t ∈ Ioo (0:ℝ) 1) : angular m α t 1 = omegaSer (m+2) α t 1 := by
  have h : angular m α t 1 = mean m α t := by simp [angular,mean]
  rw [h,(series_sum ha ho ⟨ht.1.le,ht.2⟩).2]
  exact ((mean_equation m α).unique (series_equation (N:=m+1) ha ho)
    (fun x hx => div_pos (meanAngle_pos _ _ ⟨by linarith [hx.1],hx.2⟩)
      (meanAngle_pos _ _ ⟨by norm_num,by norm_num⟩)) ht).symm

private def raySpeed (l x : ℝ) :=
  l/2 * ((1-x)^(-l-1) - (1+x)^(-l-1))

private theorem ray_equation (α : ℝ) :
    Equation 0 α (fun x => omegaOne (1-α) x 1) (raySpeed (1-α)) := by
  refine ⟨by norm_num [omegaOne],by simp [raySpeed],?_,?_⟩
  · intro x hx
    have pm := sub_pos.mpr hx.2
    have pp := add_pos_of_pos_of_nonneg zero_lt_one hx.1
    have f := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := -(1-α)) (Or.inl pm.ne')
    have g := ((hasDerivAt_id' x).const_add 1).rpow_const (p := -(1-α)) (Or.inl pp.ne')
    refine ((f.add g).div_const 2).congr_deriv ?_
    unfold raySpeed
    ring
  · intro x hx
    have pm := sub_pos.mpr hx.2
    have pp := add_pos_of_pos_of_nonneg zero_lt_one hx.1
    have pos : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have f := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := -(1-α)-1) (Or.inl pm.ne')
    have g := ((hasDerivAt_id' x).const_add 1).rpow_const (p := -(1-α)-1) (Or.inl pp.ne')
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add]
    refine ((f.sub g).const_mul ((1-α)/2)).congr_deriv ?_
    simp only [raySpeed,omegaOne,Real.rpow_sub_one pm.ne',Real.rpow_sub_one pp.ne']
    field_simp
    ring

theorem rays_series (ha : 0 < α) (ho : α < min 2 (1:ℝ))
    (ht : t ∈ Ioo (0:ℝ) 1) : omegaOne (1-α) t 1 = omegaSer 1 α t 1 := by
  have h : α < min 2 ((0+1:ℕ):ℝ) := by simpa using ho
  rw [(series_sum ha h ⟨ht.1.le,ht.2⟩).2]
  refine ((ray_equation α).unique (series_equation ha h) ?_ ht).symm
  intro x hx
  exact div_pos (add_pos (rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    (rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hx.1) _)) (by norm_num)

end Angular

section Spherical
open SecantSpectrum
variable {n : ℕ} {α a b z : ℝ}

theorem surface_factor (m : ℕ) :
    (surface (m+2)).real univ = (surface (m+1)).real univ * Riesz.meanAngle m 0 0 := by
  have r := haar_polar m ((m:ℝ)+2) (r := 1/2) (s := 1) (by norm_num) (by norm_num)
  have p := Riesz.meanAngle_pos m 0 (t:=0) ⟨by norm_num,by norm_num⟩
  have x : Riesz.angular m ((m:ℝ)+2) (1/2) 1 = 1 := by
    have h : ∀ y, Riesz.meanAngle m 0 y = Riesz.meanAngle m 0 0 := fun y => by
      simp [Riesz.meanAngle,Riesz.shell]
    rw [Riesz.angular,sub_self,one_rpow,one_mul,zero_div,h,div_self p.ne']
  rw [x,mul_one,sub_self] at r
  simpa [haarKernel,OddReflection.riesz] using r

theorem angular_mass (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (hz : z ∈ Ioo (0:ℝ) 1) :
    MovingPlanes.angularMass ((n:ℝ)-α) (standardPole n) z =
      (surface n).real univ * Riesz.omegaSer n α z 1 := by
  have hn : 1 ≤ n := by
    have p := ha.trans (lt_min_iff.mp ho).2
    exact Nat.succ_le_of_lt (by exact_mod_cast p)
  have he : MovingPlanes.angularMass ((n:ℝ)-α) (standardPole n) z =
      (haarKernel (standardPole n) ((n:ℝ)-α)).K 1 z := by
    simp only [MovingPlanes.angularMass,haarKernel,one_smul]
    rfl
  rw [he,haar_symm (standardPole_unit hn)]
  match n with
  | 0 => omega
  | 1 =>
    rw [standardPole,haar_rays_mean _ hz.1 hz.2,Nat.cast_one,Angular.rays_series ha
      (by simpa using ho) hz]
  | m+2 =>
    rw [standardPole,Nat.cast_add,Nat.cast_ofNat,haar_polar m α hz.1 hz.2,
      Angular.polar_series m ha ho hz,surface_factor]

theorem spherical_series (ha : 0 < α) (ho : α < min 2 (n:ℝ)) (a b : ℝ) (hz : z ≠ 0) :
    MovingPlanes.sphericalLag ((n:ℝ)-α) a b (standardPole n) z =
      (surface n).real univ * seriesLag n α b a z := by
  have r : exp (-|z|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hz))⟩
  rw [MovingPlanes.sphericalLag,angular_mass ha ho r,seriesLag,cylG0,ite_eq_right hz]
  ring

end Spherical

/-! ## Bare spherical equations in the physical chart -/

section Physical
open SecantSpectrum
open TailsAndChart (Raw Fields physicalSolution frozen χ LogBound Regular RadialLaw)

variable {n : ℕ} {α : ℝ} {p : TailsAndChart.Cylinder} {Z : Raw}

structure SphereParams (n : ℕ) (α : ℝ) (p : TailsAndChart.Cylinder) : Prop where
  hp : 0 < α
  ho : α < min 2 (n:ℝ)
  ha : 0 < p.A
  hb : 0 < p.B
  aP : p.A*(p.P+1) = n
  bQ : p.B*(p.Q+1) = n
  ab : p.A+p.B = (n:ℝ)-α
  pp : 0 < p.P
  pq : 0 < p.Q
  spherical : ∀ z, z ≠ 0 →
    p.G z = MovingPlanes.sphericalLag ((n:ℝ)-α) p.A p.B (standardPole n) z

structure RadialRows (p : TailsAndChart.Cylinder) (Z : Raw) : Prop where
  u : TailsAndChart.Profile Z.1
  v : TailsAndChart.Profile Z.2
  u0 : Tendsto Z.1 atBot (𝓝 0)
  v0 : Tendsto Z.2 atBot (𝓝 0)
  du : RadialDecrease p.A Z.1
  dv : RadialDecrease p.B Z.2
  eq : Z = TailsAndChart.T p 0 Z

theorem decrease_of_unroll {a : ℝ} {u : ZeroAtInftyContinuousMap ℝ ℝ}
    (d : StrictAntiOn (unroll a u) (Ioi 0)) : RadialDecrease a u := by
  intro t s ts
  have h := d (mem_Ioi.mpr (exp_pos t)) (mem_Ioi.mpr (exp_pos s)) (exp_lt_exp.mpr ts)
  simp only [unroll,log_exp,Real.exp_neg] at h
  rw [mul_sub,Real.exp_sub]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (exp_pos (a*s)))
  refine h.le.trans_eq ?_
  field_simp

theorem rows_of_fiber {x : TailsAndChart.Fields} (h : x ∈ TailsAndChart.fiber p)
    (d : StrictAntiOn (unroll p.A x.1) (Ioi 0) ∧ StrictAntiOn (unroll p.B x.2) (Ioi 0)) :
    RadialRows p (TailsAndChart.fields x) :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,decrease_of_unroll d.1,decrease_of_unroll d.2,h.1.1⟩

namespace SphereParams
variable (h : SphereParams n α p)

include h in
theorem dim : 1 ≤ n := by
  have e := h.hp.trans (lt_min_iff.mp h.ho).2
  exact Nat.succ_le_of_lt (by exact_mod_cast e)

include h in
theorem hw : 0 < (surface n).real univ := surface_pos h.dim

include h in
theorem product : 1 < p.P*p.Q := by
  have e : p.B * p.Q - p.A = α := by linear_combination h.bQ - h.ab
  have f : p.A * p.P - p.B = α := by linear_combination h.aP - h.ab
  apply lt_of_mul_lt_mul_left _ h.ha.le
  nlinarith [mul_pos h.hp h.pq,congrArg (· * p.Q) f,h.hp]

include h in
theorem series {z : ℝ} (ne : z ≠ 0) :
    p.G z = (surface n).real univ * seriesLag n α p.B p.A z :=
  (h.spherical z ne).trans (spherical_series h.hp h.ho _ _ ne)

include h in
theorem kernels :
    TailsAndChart.Kernel p.B ((surface n).real univ) p.G ∧
    TailsAndChart.Kernel p.A ((surface n).real univ) (TailsAndChart.rev p.G) := by
  have he := standardPole_unit h.dim
  have hl := sub_pos.mpr (lt_min_iff.mp h.ho).2
  have i : Integrable p.G := by
    refine (TailsAndChart.spherical_subcritical he hl (sub_lt_self _ h.hp) h.ha h.hb).congr ?_
    filter_upwards [volume.ae_ne 0] with z hz
    exact (h.spherical _ hz).symm
  refine TailsAndChart.spherical_kernel (σ := surface n)
    (y := fun v : Directions n => (v : Global.Space n))
    h.ha h.hb hl he (fun v => by simp) (fun _ => Continuous.measurable (by fun_prop)) h.hw i
    (fun z hz => ?_)
  rw [TailsAndChart.shape,h.spherical z hz,MovingPlanes.sphericalLag,←mul_assoc,←exp_add,
    show p.B * max z 0 + p.A * max (-z) 0 +
      (-p.B * max z 0 - p.A * max (-z) 0) = 0 by ring,exp_zero,one_mul]
  rfl

include h in
theorem cutoff (i e : Bool) {t : ℝ} (ht : t ≤ 0) : χ (frozen p) i e t = 0 := by
  have a : p.A < p.Q*p.B := by nlinarith [h.bQ,h.ab,h.hp]
  have b : p.B < p.P*p.A := by nlinarith [h.aP,h.ab,h.hp]
  cases e
  · simp [χ, Real.smoothTransition.zero_of_nonpos ht]
  · simp [χ,frozen,TailsAndChart.mark,not_le.mpr a,not_le.mpr b]

open TailsAndChart (T W S rev Tangent inverseCoord forward)

variable (r : RadialRows p Z)

include h r in
theorem lift :
    ∃ z : TailsAndChart.X, (0 < z.1 ⊥ ∧ 0 < z.2 ⊥) ∧
      (∀ t : ℝ, t ≤ 0 → Z.1 t = exp (p.A*t)*z.1 t ∧ Z.2 t = exp (p.B*t)*z.2 t) ∧
      W p z = S (frozen p) p 0 Z := by
  obtain ⟨k,j⟩ := h.kernels
  have c := TailsAndChart.compatible_frozen h.ha h.hb h.pp h.product
  obtain ⟨z,e,a,_,b,_⟩ := TailsAndChart.physical_lift k j r.u r.v r.u0 r.v0 h.pp h.pq
    h.product c r.eq
  refine ⟨z,⟨a,b⟩,?_,e⟩
  intro t ht
  rw [S,← r.eq] at e
  have u := congrFun (congrArg Prod.fst e) t
  have v := congrFun (congrArg Prod.snd e) t
  simp only [W,TailsAndChart.weight,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,TailsAndChart.N,
    TailsAndChart.cutRow,h.cutoff _ _ ht,zero_mul,mul_zero,add_zero,sub_zero,
    max_eq_right ht,max_eq_left (neg_nonneg.mpr ht),neg_mul_neg] at u v
  exact ⟨u.symm,v.symm⟩

include h r in
theorem regular :
    Regular p.P Z.1 ∧ Regular p.Q Z.2 ∧ LogBound Z.1 ∧ LogBound Z.2 := by
  obtain ⟨k,j⟩ := h.kernels
  have c := TailsAndChart.compatible_frozen h.ha h.hb h.pp h.product
  obtain ⟨z,_,_,e⟩ := h.lift r
  obtain ⟨δ,d,b⟩ := TailsAndChart.positive_coordinates k j r.u r.v r.u0 r.v0 h.pp h.pq
    h.product c r.eq
  let v := inverseCoord (frozen p) p Z
  have pos : ∀ t : EReal, δ < v.1.1 t ∧ δ < v.1.2 t :=
    b _ (Metric.mem_ball_self d)
  have f : forward (frozen p) p v = Z := ((TailsAndChart.split_iff (frozen p) p 0 Z _).mp
    ⟨r.eq,TailsAndChart.W_coordinates p ⟨z,e⟩⟩).1.symm
  have s := TailsAndChart.spherical_separated (standardPole_unit h.dim)
    (sub_pos.mpr (lt_min_iff.mp h.ho).2) h.ha h.hb h.spherical
  have eq : forward (frozen p) p v = T p 0 (forward (frozen p) p v) := by rw [f]; exact r.eq
  have reg := TailsAndChart.multiplied_regular (a := frozen p) k j h.pp h.pq s.1 s.2 d pos eq
  rw [f] at reg
  exact reg

end SphereParams
end Physical

section Rows
open SecantSpectrum
open TailsAndChart (Raw RadialLaw)
open scoped InnerProduct

variable {n : ℕ} {α : ℝ} {p : TailsAndChart.Cylinder} {Z : Raw}
  {D : Global.RadialData}

namespace SphereParams
variable (h : SphereParams n α p) (r : RadialRows p Z)

include h r in
theorem solution : Sol n α p.A p.B ((surface n).real univ) p.P p.Q Z.1 Z.2 := by
  obtain ⟨u,v,_⟩ := h.regular r
  refine ⟨profile_of_regular u h.pp,profile_of_regular v h.pq,r.du,r.dv,?_,?_⟩
  · intro t
    have e := congrFun (congrArg Prod.fst r.eq) t
    simp only [TailsAndChart.T,zero_mul,exp_zero,one_mul,TailsAndChart.conv] at e
    rw [e,←integral_sub_left_eq_self (fun z => p.G z * Z.2 (t-z) ^ p.Q) volume t,
      ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hs
    rw [h.series (sub_ne_zero.mpr hs.symm),sub_sub_cancel,mul_assoc]
  · intro t
    have e := congrFun (congrArg Prod.snd r.eq) t
    simp only [TailsAndChart.T,TailsAndChart.convRev] at e
    rw [e,←integral_sub_right_eq_self (fun z => p.G z * Z.1 (t+z) ^ p.P) t,
      ←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne t] with s hs
    rw [h.series (sub_ne_zero.mpr hs),←lag_neg,neg_sub,add_sub_cancel,mul_assoc]

include h r in
theorem origin :
    ∃ U > 0, Tendsto (fun t => exp (-p.A*t) * Z.1 t) atBot (𝓝 U) := by
  obtain ⟨z,b,m,_⟩ := h.lift r
  refine ⟨_,b.1,((z.1.continuous.tendsto _).comp EReal.tendsto_coe_atBot).congr' ?_⟩
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  rw [(m t ht).1,neg_mul,exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
  rfl

include h r in
theorem vmax : ∃ C > 0, ∀ t, Z.2 t ≤ C * exp (p.B*t) := by
  obtain ⟨z,b,m,_⟩ := h.lift r
  obtain ⟨B,w⟩ := r.v.bounded
  have pb := (r.v.pos 0).trans_le (w _)
  refine ⟨max ‖z.2‖ B,pb.trans_le (le_max_right _ _),fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [(m t ht).2,mul_comm]
    exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans
      (z.2.norm_coe_le_norm _)).trans (le_max_left _ _)) (exp_pos _).le
  · exact (w t).trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (pb.trans_le (le_max_right _ _)).le (one_le_exp_iff.mpr (mul_nonneg h.hb.le ht))))

def cylinder : Cylinder n α ((surface n).real univ) where
  hp := h.hp
  ho := h.ho
  hw := h.hw
  a := p.A
  b := p.B
  P := p.P
  Q := p.Q
  ha := h.ha
  hb := h.hb
  ab := h.ab
  hP := h.aP
  hQ := h.bQ
  u := Z.1
  v := Z.2
  sol := h.solution r
  U := (h.origin r).choose
  pU := (h.origin r).choose_spec.1
  origin := (h.origin r).choose_spec.2
  vmax := h.vmax r

def law (L : RadialLaw D p Z) :
    RadialLaw D (h.cylinder r).system ((h.cylinder r).u,(h.cylinder r).v) where
  M := L.M
  pos := L.pos
  left := L.left
  right := L.right
  kernel t y ne := by
    rw [L.kernel t y ne,h.series (sub_ne_zero.mpr ne)]
    rfl

include h r in
theorem dilation (L : RadialLaw D p Z) :
    ∃ f : Riesz.L2 D.μ, f ≠ 0 ∧ f = (p.P*p.Q) • D.C ((D.C†) f) := by
  obtain ⟨u,v,b,c⟩ := h.regular r
  obtain ⟨k,j⟩ := h.kernels
  obtain ⟨f,e,s⟩ := L.scale k j h.pp h.pq u v b c r.eq
  refine ⟨f,?_,s⟩
  intro z
  have zero : ∀ᵐ x ∂D.μ, f x = 0 := by rw [z]; exact Lp.coeFn_zero _ _ _
  obtain ⟨M,hm,a⟩ := b
  apply MorseCompactness.dilation_mode_not_ae_zero (P:=p.P) hm u.pos
    (fun t => (u.diff t).hasDerivAt) a u.energy
  filter_upwards [e,TailsAndChart.score_ae (R:=fun x => f x = 0) u L.pos L.left zero] with t ht he
  exact ht.symm.trans he

include h r in
theorem morse (L : RadialLaw D p Z) (variation : p.P * p.Q * D.second ≤ 1) :
    p.P*p.Q * D.second = 1 ∧ p.P*p.Q * D.third < 1 :=
  MorseCompactness.extremizer_morse_exact D h.pp h.pq h.product variation (h.dilation r L)

end SphereParams
end Rows

section Dual
open scoped InnerProduct
open TailsAndChart (Raw RadialLaw rev)

def dual (p : TailsAndChart.Cylinder) : TailsAndChart.Cylinder :=
  ⟨p.B,p.A,p.Q,p.P,rev p.G⟩

variable {n : ℕ} {α : ℝ} {p : TailsAndChart.Cylinder} {Z : Raw}

theorem SphereParams.dual_params (h : SphereParams n α p) : SphereParams n α (dual p) := by
  refine ⟨h.hp,h.ho,h.hb,h.ha,h.bQ,h.aP,(add_comm _ _).trans h.ab,h.pq,h.pp,?_⟩
  intro z hz
  change p.G (-z) = MovingPlanes.sphericalLag _ p.B p.A _ z
  rw [h.series (neg_ne_zero.mpr hz),lag_neg,spherical_series h.hp h.ho _ _ hz]

theorem RadialRows.dual_rows (r : RadialRows p Z) : RadialRows (dual p) Z.swap := by
  refine ⟨r.v,r.u,r.v0,r.u0,r.dv,r.du,?_⟩
  apply Prod.ext
  · simpa only [TailsAndChart.T,dual,Prod.fst_swap,Prod.snd_swap,zero_mul,exp_zero,
      one_mul,TailsAndChart.convRev_eq] using congrArg Prod.snd r.eq
  · simpa only [TailsAndChart.T,dual,Prod.fst_swap,Prod.snd_swap,zero_mul,exp_zero,
      one_mul,TailsAndChart.convRev_eq,show rev (rev p.G) = p.G by ext; simp [rev]] using!
        congrArg Prod.fst r.eq

def transpose (D : Global.RadialData) : Global.RadialData where
  μ := D.ν
  ν := D.μ
  probμ := D.probν
  probν := D.probμ
  atomμ := D.atomν
  atomν := D.atomμ
  suppμ := D.suppν
  suppν := D.suppμ
  fullμ := D.fullν
  fullν := D.fullμ
  K := Function.swap D.K
  law := by
    let _ := D.probμ
    let _ := D.probν
    exact D.law.flip
  geometry := by
    rcases D.geometry with ⟨⟨d⟩⟩ | ⟨h,o,p⟩
    · exact Or.inl ⟨⟨d.mean,d.mass,d.Y,d.X,d.mpos,d.ypos,d.xpos,d.ydec,d.xdec,d.right,d.left⟩⟩
    · refine Or.inr ⟨h.flip,?_,fun x y => p y x⟩
      intro x t y s hx hy
      rw [min_comm] at hx hy
      simpa only [Function.swap,mul_comm] using o y s x t hy hx
  C := D.C†
  measurable := D.measurable.comp measurable_swap
  compactC := (IsCompactOperator.adjoint_iff _).mpr D.compactC
  reprC := TailsAndChart.adjoint_probability D

def transpose_law {D : Global.RadialData} (L : RadialLaw D p Z) :
    RadialLaw (transpose D) (dual p) Z.swap :=
  ⟨L.M,L.pos,L.right,L.left,L.reverse⟩

theorem transpose_second (D : Global.RadialData) : (transpose D).second = D.second := by
  rw [←radialData_singularValue_one_sq,←radialData_singularValue_one_sq D,
    adjoint_numbers]
  rfl

theorem transpose_third (D : Global.RadialData) : (transpose D).third = D.third := by
  rw [←radialData_singularValue_two_sq,←radialData_singularValue_two_sq D,
    adjoint_numbers]
  rfl

/-- The unweighted cylinder at the original exponents. -/
def physicalSystem (E : Global.Exponents n) : TailsAndChart.Cylinder where
  A := E.a-E.β
  B := E.b-E.γ
  P := E.P
  Q := E.Q
  G := MovingPlanes.sphericalLag ((n:ℝ)-E.α) (E.a-E.β) (E.b-E.γ) (SecantSpectrum.standardPole n)

theorem physical_params (E : Global.Exponents n) (hb : E.β = 0) (hg : E.γ = 0)
    (ho : E.α < 2) : SphereParams n E.α (physicalSystem E) := by
  have e := Riesz.steinWeiss E.admissible
  refine ⟨E.admissible.order,lt_min ho E.admissible.subdim,e.A_pos,e.B_pos,?_,?_,
    e.sumAB,e.P_pos,e.Q_pos,fun _ _ => rfl⟩
  · change (E.a-E.β)*(E.P+1) = n
    rw [hb,sub_zero,Global.Exponents.a,Global.Exponents.P,div_mul_cancel₀ _ (add_pos e.P_pos zero_lt_one).ne']
  · change (E.b-E.γ)*(E.Q+1) = n
    rw [hg,sub_zero,Global.Exponents.b,Global.Exponents.Q,div_mul_cancel₀ _ (add_pos e.Q_pos zero_lt_one).ne']

end Dual

section Points
open scoped InnerProduct
open TailsAndChart (Raw RadialLaw)

variable {n : ℕ} {α : ℝ}

/-- Optimality in probability coordinates. The constant pair attains one.
Testing on bounded nonnegative multipliers is enough. -/
def Maximal (D : Global.RadialData) (p r : ℝ) : Prop :=
  ∀ h : Riesz.L2 D.μ, ∀ k : Riesz.L2 D.ν, ∀ B : ℝ,
    (∀ᵐ x ∂D.μ, h x ∈ Icc (0:ℝ) B) → (∀ᵐ y ∂D.ν, k y ∈ Icc (0:ℝ) B) →
    ⟪h,D.C k⟫ ≤ (∫ x, h x ^ p ∂D.μ) ^ (1/p) * (∫ y, k y ^ r ∂D.ν) ^ (1/r)

theorem variation_of_maximal {D : Global.RadialData} {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    (h : Maximal D p r) : (1/(p-1))*(1/(r-1))*D.second ≤ 1 := by
  let _ := D.probμ
  let _ := D.probν
  have hu := Riesz.row_unit D.law D.reprC
  have hv := Riesz.col_unit D.law D.measurable
    (D.positive.mono fun _ hh => hh.mono fun _ q => q.le) D.reprC
  refine MorseCompactness.radialData_second_variation D (one_div_pos.mpr (sub_pos.mpr hp))
    (one_div_pos.mpr (sub_pos.mpr hr))
    (MorseCompactness.second_variation_centered_bound hp hr hu ?_)
  intro f g B pb cf cg bf bg
  rw [Riesz.sq_norm,Riesz.sq_norm]
  apply MorseCompactness.second_variation_bounded hp hr pb (Lp.aestronglyMeasurable f)
    (Lp.aestronglyMeasurable g) bf bg cf cg
  intro ε pe b
  have shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : Riesz.L2 μ) (p : ℝ)
      (bx : ∀ᵐ t ∂μ, |x t| ≤ B) :
      (∀ᵐ t ∂μ, (Riesz.unitFn μ + ε • x : Riesz.L2 μ) t ∈ Icc (0:ℝ) 2) ∧
      (∫ t, (Riesz.unitFn μ + ε • x : Riesz.L2 μ) t ^ p ∂μ) =
        ∫ t, (1 + ε * x t)^p ∂μ := by
    have e : ∀ᵐ t ∂μ, (Riesz.unitFn μ + ε • x : Riesz.L2 μ) t = 1 + ε * x t := by
      filter_upwards [Lp.coeFn_add (Riesz.unitFn μ) (ε • x),Riesz.unit_ae (μ:=μ),
        Lp.coeFn_smul ε x] with t h₁ h₂ h₃
      rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,smul_eq_mul]
    refine ⟨?_,integral_congr_ae (e.mono fun _ l => congrArg (· ^ p) l)⟩
    filter_upwards [e,bx] with t he ht
    rw [he]
    have a : |ε*x t| ≤ 1/2 := by
      rw [abs_mul,abs_of_pos pe]
      exact (mul_le_mul_of_nonneg_left ht pe.le).trans b
    obtain ⟨l,u⟩ := abs_le.mp a
    constructor <;> linarith
  obtain ⟨a,e⟩ := shift f p bf
  obtain ⟨c,w⟩ := shift g r bg
  have b := h _ _ 2 a c
  have i : ⟪Riesz.unitFn D.μ,D.C g⟫ = 0 := by
    rw [←ContinuousLinearMap.adjoint_inner_left,hv,real_inner_comm,Riesz.unit_inner]
    exact cg
  have j : ⟪f,Riesz.unitFn D.μ⟫ = 0 := by rw [Riesz.unit_inner]; exact cf
  have k : ⟪Riesz.unitFn D.μ,Riesz.unitFn D.μ⟫ = 1 := by
    rw [Riesz.unit_inner,integral_congr_ae (Riesz.unit_ae (μ:=D.μ)),integral_const,
      probReal_univ,smul_eq_mul,mul_one]
  rw [e,w,map_add,map_smul,hu,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    i,j,k] at b
  linarith

/-- Physical radial solution with a nonpositive constrained second variation.
Neither the origin value, the dilation mode nor spectral simplicity is input. -/
structure Point (n : ℕ) (α : ℝ) where
  p : TailsAndChart.Cylinder
  Z : Raw
  D : Global.RadialData
  params : SphereParams n α p
  rows : RadialRows p Z
  law : RadialLaw D p Z
  variation : p.P*p.Q * D.second ≤ 1

namespace Point

def of_maximal (E : Global.Exponents n) (hb : E.β = 0) (hg : E.γ = 0) (ho : E.α < 2)
    {x : TailsAndChart.Fields} (sol : x ∈ TailsAndChart.fiber (physicalSystem E))
    (dec : StrictAntiOn (SecantSpectrum.unroll (E.a-E.β) x.1) (Ioi 0) ∧
      StrictAntiOn (SecantSpectrum.unroll (E.b-E.γ) x.2) (Ioi 0))
    {D : Global.RadialData} (L : RadialLaw D (physicalSystem E) (TailsAndChart.fields x))
    (opt : Maximal D E.p E.r) : Point n E.α :=
  ⟨_,_,D,physical_params E hb hg ho,rows_of_fiber sol dec,L,
    variation_of_maximal (Riesz.steinWeiss E.admissible).p_gt
      (Riesz.steinWeiss E.admissible).r_gt opt⟩

variable (x : Point n α)

def value := x.p.P * x.p.Q * x.D.third

theorem gap : x.value < 1 := (x.params.morse x.rows x.law x.variation).2

def swap : Point n α where
  p := dual x.p
  Z := x.Z.swap
  D := transpose x.D
  params := x.params.dual_params
  rows := x.rows.dual_rows
  law := transpose_law x.law
  variation := by
    rw [transpose_second]
    change x.p.Q*x.p.P * x.D.second ≤ 1
    rw [mul_comm x.p.Q]
    exact x.variation

theorem swap_value : x.swap.value = x.value := by
  change x.p.Q * x.p.P * (transpose x.D).third = _
  rw [transpose_third,mul_comm x.p.Q]
  rfl

end Point
end Points

namespace Point
variable {n : ℕ} {α : ℝ}

/-- Endpoint extraction from the two original cylindrical rows with the
physical probability law. Scales and log regularity may depend on the member. -/
theorem edgeP (x : ℕ → Point n α) (l : Tendsto (fun i => (x i).p.P) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (fun j => (x (φ j)).value)) :=
  Cylinder.edge (fun i => (x i).params.cylinder (x i).rows) l (fun i => (x i).D)
    (fun i => (x i).params.law (x i).rows (x i).law)
    (fun i => ((x i).params.morse (x i).rows (x i).law (x i).variation).1)

theorem edgeQ (x : ℕ → Point n α) (l : Tendsto (fun i => (x i).p.Q) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (fun j => (x (φ j)).value)) := by
  simpa only [swap_value] using edgeP (fun i => (x i).swap) l

def orient (x : Point n α) : Point n α := if x.p.Q ≤ x.p.P then x else x.swap

theorem orient_value (x : Point n α) : x.orient.value = x.value := by
  unfold orient
  split <;> simp [swap_value]

theorem orient_exponent (x : Point n α) : x.orient.p.P = max x.p.P x.p.Q := by
  unfold orient
  split
  · rename_i h
    exact (max_eq_left h).symm
  · rename_i h
    exact (max_eq_right (le_of_not_ge h)).symm

/-- A sequence may alternate between the two endpoints. No realization of
the limiting operator or subsequence is required from the caller. -/
theorem edge (x : ℕ → Point n α)
    (l : Tendsto (fun i => max (x i).p.P (x i).p.Q) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (fun j => (x (φ j)).value)) := by
  simp_rw [← orient_exponent] at l
  simpa only [orient_value] using edgeP (fun i => (x i).orient) l

/-- A single bound below one for *all* the radial Morse-one solutions in
both sufficiently small endpoint neighborhoods. -/
theorem uniform_near_edges (n : ℕ) (α : ℝ) :
    ∃ C : ℝ, ∃ b < (1:ℝ), ∀ x : Point n α, C ≤ max x.p.P x.p.Q → x.value ≤ b := by
  by_contra! bad
  have pick (i : ℕ) : ∃ x : Point n α, (i:ℝ) ≤ max x.p.P x.p.Q ∧
      1 - 1/((i:ℝ)+1) < x.value :=
    bad i _ (sub_lt_self _ (by positivity))
  choose x hi lo using pick
  have l : Tendsto (fun i => (x i).value) atTop (𝓝 1) := by
    have k := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le k tendsto_const_nhds
      (fun i => (lo i).le) (fun i => (x i).gap.le)
  obtain ⟨φ,m,⟨d⟩⟩ := edge x (tendsto_atTop_mono hi tendsto_natCast_atTop_atTop)
  exact d.gap.2.ne (tendsto_nhds_unique d.gap.1 (l.comp m.tendsto_atTop))

/-- Along a continuous parametrization of the scaled third value, the two
endpoint alternatives alone suffice. -/
theorem uniform_branch (x : ℝ → Point n α)
    (cont : ContinuousOn (fun c => (x c).value) (Ioo 0 1))
    (l : Tendsto (fun c => (x c).p.P) (𝓝[>] 0) atTop)
    (r : Tendsto (fun c => (x c).p.Q) (𝓝[<] 1) atTop) :
    sSup ((fun c => (x c).value) '' Ioo 0 1) < 1 := by
  refine LeftEdge.uniform_gap (fun c => (x c).p.P) (fun c => (x c).p.Q)
    (fun c => (x c).D.third) cont (fun c _ => ⟨(x c).D,
      mul_pos (x c).params.pp (x c).params.pq,
      ((x c).params.morse (x c).rows (x c).law (x c).variation).1,rfl⟩) ?_
  intro u hu lim
  rcases lim with a | a
  · exact edgeP (x ∘ u) (l.comp (tendsto_nhdsWithin_iff.mpr
      ⟨a,Eventually.of_forall fun i => (hu i).1⟩))
  · exact edgeQ (x ∘ u) (r.comp (tendsto_nhdsWithin_iff.mpr
      ⟨a,Eventually.of_forall fun i => (hu i).2⟩))

end Point

/-- A compact part of the Morse graph, without a global choice of extremizer. -/
structure Arc (Z : Type*) [TopologicalSpace Z] where
  points : Set Z
  pq : Z → ℝ
  D : Z → Global.RadialData
  pos : ∀ x ∈ points, 0 < pq x
  morse : ∀ x ∈ points, pq x * (D x).second = 1
  compact : IsCompact points
  cont : ContinuousOn (fun x => pq x * (D x).third) points

namespace Arc
variable {Z : Type*} [TopologicalSpace Z]

def values (A : Arc Z) : Set ℝ := (fun x => A.pq x * (A.D x).third) '' A.points

theorem bound (A : Arc Z) : ∃ c < (1:ℝ), ∀ y ∈ A.values, y ≤ c := by
  rcases A.points.eq_empty_or_nonempty with e | ne
  · exact ⟨0,zero_lt_one,by simp [values,e]⟩
  obtain ⟨x,hx,m⟩ := A.compact.exists_isMaxOn ne A.cont
  refine ⟨_,(A.D x).morse_gap (A.pos x hx) (A.morse x hx),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact m hy

def of_path (B : Global.Path Z) : Arc (Global.Segment × Z) where
  points := Secant.familyGraph B.morse
  pq x := B.pq x.1
  D x := B.radial x.1 x.2
  pos x _ := zero_lt_one.trans (B.hyperbola x.1)
  morse _ h := h.2
  compact := B.compact
  cont x h := (B.continuity x.1 x.2 h.1).mono fun _ i => i.1

end Arc

/-- Two compact arcs suffice for the interior, for instance the segments
from the conformal parameter to the two ends of a closed subinterval.
The branch may be set-valued. -/
theorem uniform_radial_gap_of_arcs {Z : Type*} [TopologicalSpace Z] {n : ℕ} {α : ℝ}
    (F : Set (Point n α))
    (cover : ∀ C : ℝ, ∃ A B : Arc Z, ∀ x ∈ F, max x.p.P x.p.Q < C →
      x.value ∈ A.values ∪ B.values) :
    sSup (Point.value '' F) < 1 := by
  obtain ⟨C,b,p,e⟩ := Point.uniform_near_edges n α
  obtain ⟨A,B,c⟩ := cover C
  obtain ⟨a,pa,ha⟩ := A.bound
  obtain ⟨d,pd,hd⟩ := B.bound
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h,Real.sSup_empty]
  refine lt_of_le_of_lt (csSup_le (h.image _) ?_) (max_lt p (max_lt pa pd))
  rintro _ ⟨x,hx,rfl⟩
  rcases le_or_gt C (max x.p.P x.p.Q) with l | l
  · exact (e x l).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  rcases c x hx l with i | i
  · exact (ha _ i).trans (le_max_left _ _)
  · exact (hd _ i).trans (le_max_right _ _)

/-! ## No return and localization of sublinear solutions -/

section Valleys

variable {x y t c : ℝ} {u : ℝ → ℝ}

theorem between_hits (hu : Continuous u) (l : x ≤ t) (r : t ≤ y)
    (hx : c ≤ u x) (hy : c ≤ u y) (ht : u t < c) :
    ∃ a b, a ≤ t ∧ t ≤ b ∧ u a = c ∧ u b = c ∧ ∀ s ∈ Icc a b, u s ≤ c := by
  let L := Icc x t ∩ u ⁻¹' {c}
  let R := Icc t y ∩ u ⁻¹' {c}
  have a : IsCompact L := isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
  have b : IsCompact R := isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
  have i : L.Nonempty := intermediate_value_Icc' l hu.continuousOn ⟨ht.le,hx⟩
  have j : R.Nonempty := intermediate_value_Icc r hu.continuousOn ⟨ht.le,hy⟩
  obtain ⟨s,hs,m⟩ := a.exists_isMaxOn i continuousOn_id
  obtain ⟨w,hw,n⟩ := b.exists_isMinOn j continuousOn_id
  refine ⟨s,w,hs.1.2,hw.1.1,hs.2,hw.2,?_⟩
  intro z hz
  rcases le_total z t with q | q
  · by_contra! p
    obtain ⟨k,hk,e⟩ := intermediate_value_Icc' q hu.continuousOn ⟨ht.le,p.le⟩
    have g : k ≤ s := m (show k ∈ L from ⟨⟨hs.1.1.trans (hz.1.trans hk.1),hk.2⟩,e⟩)
    have eq := le_antisymm hk.1 (g.trans hz.1)
    exact p.ne' (by rwa [eq])
  · by_contra! p
    obtain ⟨k,hk,e⟩ := intermediate_value_Icc q hu.continuousOn ⟨ht.le,p.le⟩
    have g : w ≤ k := n (show k ∈ R from ⟨⟨hk.1,hk.2.trans (hz.2.trans hw.1.2)⟩,e⟩)
    have eq := le_antisymm hk.2 (hz.2.trans g)
    exact p.ne' (by rwa [←eq])

theorem decay_on {F : ℝ → ℝ} (d : Differentiable ℝ F) (h : x ≤ y)
    (le : ∀ z ∈ Icc x y, deriv F z ≤ -c * F z) :
    F y ≤ exp (-c*(y-x)) * F x := by
  let g := fun z => exp (c*z)*F z
  have f (z : ℝ) : HasDerivAt g (exp (c*z) * (c*F z + deriv F z)) z := by
    refine ((((hasDerivAt_id' z).const_mul c).exp).fun_mul (d z).hasDerivAt).congr_deriv ?_
    ring
  have a : AntitoneOn g (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun _ _ => (f _).continuousAt.continuousWithinAt)
    (fun _ _ => (f _).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [(f z).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (by linarith [le z (interior_subset hz)]))
  have b := a (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  apply le_of_mul_le_mul_left _ (exp_pos (c*y))
  refine b.trans_eq ?_
  rw [←mul_assoc,←exp_add,show c*y + -c*(y-x) = c*x by ring]

theorem growth_on {F : ℝ → ℝ} (d : Differentiable ℝ F) (h : x ≤ y)
    (le : ∀ z ∈ Icc x y, c * F z ≤ deriv F z) :
    F x ≤ exp (-c*(y-x)) * F y := by
  let g := fun z => exp (-c*z)*F z
  have f (z : ℝ) : HasDerivAt g (exp (-c*z) * (-c*F z + deriv F z)) z := by
    refine ((((hasDerivAt_id' z).const_mul (-c)).exp).fun_mul (d z).hasDerivAt).congr_deriv ?_
    ring
  have a : MonotoneOn g (Icc x y) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ _ => (f _).continuousAt.continuousWithinAt)
    (fun _ _ => (f _).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [(f z).deriv]
      exact mul_nonneg (exp_pos _).le
        (by linarith [le z (interior_subset hz)]))
  have b := a (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  apply le_of_mul_le_mul_left _ (exp_pos (-c*x))
  refine b.trans_eq ?_
  rw [←mul_assoc,←exp_add,show -c*x + -c*(y-x) = -c*y by ring]

variable {n : ℕ} {α a b ω P Q : ℝ}

private theorem pass_left {L : ℝ → ℝ} {K D : ℝ} (p : 0 < Q) (pd : 0 < D)
    (pk : 0 < K) (nn : ∀ t, 0 ≤ L t)
    (u₁ : D * L x ^ Q ≤ u x) (u₂ : u y ≤ K * L y ^ Q)
    (e : L y ≤ exp (-(a/2)*(y-x)) * L x) :
    u y ≤ K / D * exp (-(a*Q/2)*(y-x)) * u x := by
  have t := (Real.rpow_le_rpow (nn y) e p.le)
  rw [Real.mul_rpow (exp_pos _).le (nn _),←exp_mul,
    show -(a/2)*(y-x)*Q = -(a*Q/2)*(y-x) by ring] at t
  refine u₂.trans ((mul_le_mul_of_nonneg_left t pk.le).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left u₁
    (mul_pos (div_pos pk pd) (exp_pos _)).le)
  field_simp

variable (h : Strip n α a b ω P Q)


def Crossing (n : ℕ) (α a b ω P Q F η : ℝ) : Prop :=
  ∀ (u v : ℝ → ℝ), Sol n α a b ω P Q u v →
    ∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ η) →
    (∀ x ∈ S, ∀ y ∈ S, x ≤ y → u y ≤ F * exp (-(a*Q/2)*(y-x)) * u x) ∨
    (∀ x ∈ S, ∀ y ∈ S, x ≤ y → u x ≤ F * exp (-(a/2)*(y-x)) * u y)

include h in
theorem Strip.travel :
    ∃ F ≥ (1:ℝ), ∃ η > 0, Crossing n α a b ω P Q F η := by
  obtain ⟨C,pc,K,pk,η,pe,H⟩ := h.valley
  let D := ω/n * ω^Q
  let E := C * (1+a/2)
  have pd : 0 < D := mul_pos h.coeff (rpow_pos_of_pos h.hw _)
  have ef : 0 < E := mul_pos pc (add_pos zero_lt_one (half_pos h.ha))
  let F := max 1 (max (K/D) (E/ω))
  refine ⟨F,le_max_left _ _,η,pe,?_⟩
  intro u v r S conn small
  obtain ⟨sys,dich⟩ := H u v r
  let L := past a (fun z => u z^P)
  let N := future a (fun z => v z^Q)
  have nn (s) : 0 ≤ L s := mul_nonneg (exp_pos _).le (integral_nonneg fun t =>
    mul_nonneg (exp_pos _).le (r.hu.source.nonneg _))
  have dL : Differentiable ℝ L := fun t => (sys t).2.2.2.2.2.1.differentiableAt
  have dN : Differentiable ℝ N := fun t => (sys t).2.2.2.2.2.2.differentiableAt
  rcases dich S conn small with l | l
  · left
    intro x xx y yy xy
    have sub : Icc x y ⊆ S := conn.Icc_subset xx yy
    have u₁ : D * L x ^ Q ≤ u x := by
      unfold D
      rw [mul_assoc,←Real.mul_rpow h.hw.le (nn x)]
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg h.hw.le (nn x))
        (sys x).1 h.q.le) h.coeff.le).trans
          (row_lower h.hp h.ho h.hb h.ha h.hw h.hQ r.hv r.hu.pos r.dv r.left x)
    have k := pass_left h.q pd pk nn u₁ (l y yy).1 (decay_on dL xy fun t ht => (l t (sub ht)).2.2)
    exact k.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (exp_pos _).le)
        (r.hu.pos x).le)
  · right
    intro x xx y yy xy
    have sub : Icc x y ⊆ S := conn.Icc_subset xx yy
    have s := (l x xx).2.2
    rw [(sys x).2.2.2.2.2.2.deriv] at s
    have e : u x ≤ E * N x := by
      refine (sys x).2.2.2.2.1.trans ?_
      unfold E N
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) pc.le
    have z := growth_on dN xy fun t ht => (l t (sub ht)).2.2
    have w : N y ≤ u y / ω := (le_div_iff₀ h.hw).mpr (by rw [mul_comm]; exact (sys y).2.1)
    refine e.trans ((mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left w
      (exp_pos _).le)) ef.le).trans ?_)
    rw [show E * (exp (-(a/2)*(y-x)) * (u y/ω)) =
      E/ω * exp (-(a/2)*(y-x)) * u y by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (exp_pos _).le)
        (r.hu.pos _).le


variable {F η : ℝ} {v : ℝ → ℝ}

include h in
theorem Crossing.floor (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F)
    (d : Sol n α a b ω P Q u v) (hx : η ≤ u x) (hy : η ≤ u y)
    (ht : t ∈ Icc x y) : η / F ≤ u t := by
  have pf : 0 < F := zero_lt_one.trans_le f
  rw [div_le_iff₀ pf,mul_comm]
  by_cases g : η ≤ u t
  · exact g.trans (le_mul_of_one_le_left (d.hu.pos _).le f)
  obtain ⟨l,r,lt,tr,el,er,lo⟩ := between_hits d.hu.diff.continuous ht.1 ht.2 hx hy
    (lt_of_not_ge g)
  have m (c s : ℝ) (pc : 0 < c) (ps : 0 ≤ s) : F * exp (-c*s) ≤ F :=
    mul_le_of_le_one_right pf.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pc.le) ps))
  have i : t ∈ Icc l r := ⟨lt,tr⟩
  rcases V u v d _ isPreconnected_Icc lo with a₁ | b₁
  · rw [←er]
    exact (a₁ t i r (right_mem_Icc.mpr (lt.trans tr)) tr).trans
      (mul_le_mul_of_nonneg_right (m _ _ (half_pos (mul_pos h.ha h.q)) (sub_nonneg.mpr tr))
        (d.hu.pos t).le)
  · rw [←el]
    exact (b₁ l (left_mem_Icc.mpr (lt.trans tr)) t i lt).trans
      (mul_le_mul_of_nonneg_right (m _ _ (half_pos h.ha) (sub_nonneg.mpr lt))
        (d.hu.pos t).le)

theorem Crossing.smaller (V : Crossing n α a b ω P Q F η) (le : c ≤ η) :
    Crossing n α a b ω P Q F c :=
  fun u v r S i h => V u v r S i fun t ht => (h t ht).trans le

include h in
theorem Crossing.span (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F) (pe : 0 < η)
    (d : Sol n α a b ω P Q u v) (hx : η ≤ u x) (hy : η ≤ u y)
    {E : ℝ} (en : (∫ t, u t ^ (P+1)) ≤ E) (xy : x ≤ y) :
    y-x ≤ E / (η/F)^(P+1) := by
  have i : Integrable (fun t => u t ^ (P+1)) := by
    obtain ⟨_,b⟩ := d.hu.bound
    simp_rw [fun t => Real.rpow_add_one (d.hu.pos t).ne' P]
    exact d.hu.source.integ.mul_bdd d.hu.diff.continuous.aestronglyMeasurable (ae_of_all _ b)
  have p := div_pos pe (zero_lt_one.trans_le f)
  rw [le_div_iff₀ (rpow_pos_of_pos p _)]
  have m : (∫ _t in Icc x y, (η/F)^(P+1)) ≤ ∫ t in Icc x y, u t ^ (P+1) := by
    refine integral_mono_ae (integrable_const _) i.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact rpow_le_rpow p.le (V.floor h f d hx hy ht) (add_pos h.p zero_lt_one).le
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr xy),smul_eq_mul] at m
  exact m.trans ((setIntegral_le_integral i (ae_of_all _ fun t =>
    Real.rpow_nonneg (d.hu.pos t).le _)).trans en)

private theorem impossible_tail {k M r : ℝ} (pk : 0 < k) (p : 0 < c)
    (hi : ∀ t : ℝ, r ≤ t → c ≤ F * exp (-k*(t-r)) * M) : False := by
  have l := Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-r)
    tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr pk))
  have t : Tendsto (fun t => F * exp (-k*(t-r)) * M) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (l.const_mul F).mul_const M
  exact p.not_ge (ge_of_tendsto t ((eventually_ge_atTop r).mono hi))

include h in
theorem Crossing.tails (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F)
    (d : Sol n α a b ω P Q u v)
    {R : ℝ} (low : ∀ t, R ≤ |t| → u t ≤ η) :
    ∀ t, R ≤ |t| → u t ≤ F * exp (-(a*Q/2)*(|t|-R)) * cap n ω P Q := by
  have pf : 0 < F := zero_lt_one.trans_le f
  have le (k t r : ℝ) : F * exp (-k*(t-r)) * u r ≤ F * exp (-k*(t-r)) * cap n ω P Q :=
    mul_le_mul_of_nonneg_left (h.maxima d r).1 (mul_pos pf (exp_pos _)).le
  have r (t : ℝ) (ht : t ∈ Ici R) : u t ≤ η := low t (ht.trans (le_abs_self _))
  have l (t : ℝ) (ht : t ∈ Iic (-R)) : u t ≤ η :=
    low t ((le_neg.mp ht).trans (neg_le_abs _))
  intro t ht
  rcases le_total 0 t with e | e
  · rw [abs_of_nonneg e] at *
    rcases V u v d _ isPreconnected_Ici r with g | g
    · exact (g R self_mem_Ici t ht ht).trans (le _ _ _)
    exfalso
    refine impossible_tail (F:=F) (M:=cap n ω P Q) (r:=R) (half_pos h.ha)
      (d.hu.pos R) (fun s hs => ?_)
    exact (g R self_mem_Ici s hs hs).trans
      (mul_le_mul_of_nonneg_left (h.maxima d s).1 (mul_pos pf (exp_pos _)).le)
  · rw [abs_of_nonpos e] at *
    rcases V u v d _ isPreconnected_Iic l with g | g
    · exfalso
      refine impossible_tail (F:=F) (M:=cap n ω P Q) (r:=R)
        (half_pos (mul_pos h.ha h.q)) (d.hu.pos (-R)) (fun s hs => ?_)
      have k := g (-s) (neg_le_neg hs) (-R) self_mem_Iic (neg_le_neg hs)
      rw [neg_sub_neg] at k
      exact k.trans (mul_le_mul_of_nonneg_left (h.maxima d _).1 (mul_pos pf (exp_pos _)).le)
    have z := g t (le_neg.mpr ht) (-R) self_mem_Iic (le_neg.mpr ht)
    rw [show -R-t = -t-R by ring] at z
    refine z.trans (mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) pf.le)
      (h.maxima d _).1 (d.hu.pos _).le (mul_pos pf (exp_pos _)).le)
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.ha,h.small]) (sub_nonneg.mpr ht)

include h in
theorem Strip.uniform_tails {E δ : ℝ} (pe : 0 < E) (pd : 0 < δ) :
    ∃ F ≥ (1:ℝ), ∃ R > 0, ∀ u v, Sol n α a b ω P Q u v → δ ≤ u 0 →
      (∫ t, u t ^ (P+1)) ≤ E → ∀ t, R ≤ |t| →
        u t ≤ F * exp (-(a*Q/2)*(|t|-R)) * cap n ω P Q := by
  obtain ⟨F,f,η,p,V⟩ := h.travel
  let c := min δ η
  have pc : 0 < c := lt_min pd p
  have pf : 0 < F := zero_lt_one.trans_le f
  have W := V.smaller (min_le_right δ η)
  let R := E / (c/F)^(P+1) + 1
  refine ⟨F,f,R,by unfold R; positivity,?_⟩
  intro u v d zero en
  refine W.tails h f d (fun t ht => ?_)
  by_contra! k
  have m : c ≤ u 0 := (min_le_left _ _).trans zero
  have z : |t| ≤ E / (c/F)^(P+1) := by
    rcases le_total 0 t with e | e
    · rw [abs_of_nonneg e]
      simpa only [sub_zero] using W.span h f pc d m k.le en e
    rw [abs_of_nonpos e]
    simpa only [zero_sub] using W.span h f pc d k.le m en e
  exact (lt_add_one _).not_ge (ht.trans z)

end Valleys

section Localized
open TailsAndChart (Fields)
open MorseCompactness (convolution_diff_le)

variable {n : ℕ} {α a b ω P Q : ℝ} {u v G : ℝ → ℝ}

theorem Sol.shift (d : Sol n α a b ω P Q u v) (s : ℝ) :
    Sol n α a b ω P Q (fun t => u (t+s)) (fun t => v (t+s)) := by
  constructor
  · simpa only [show ∀ w : ℝ → ℝ, rescale 1 s w = fun t => w (t+s) by
      intro w; ext; simp [rescale]] using rescaled_profile d.hu zero_lt_one s
  · simpa only [show ∀ w : ℝ → ℝ, rescale 1 s w = fun t => w (t+s) by
      intro w; ext; simp [rescale]] using rescaled_profile d.hv zero_lt_one s
  · intro t r tr
    simpa only [add_sub_add_right_eq_sub] using d.du _ _ (add_lt_add_left tr s)
  · intro t r tr
    simpa only [add_sub_add_right_eq_sub] using d.dv _ _ (add_lt_add_left tr s)
  · intro t
    simpa only [rescale,div_one,one_rpow,mul_one] using
      rescale_row (d:=1) zero_lt_one d.hv.pos d.left s t
  · intro t
    simpa only [rescale,div_one,one_rpow,mul_one] using
      rescale_row (d:=1) zero_lt_one d.hu.pos d.right s t

theorem Sol.fields (d : Sol n α a b ω P Q u v) : ∃ x : Fields, (⇑x.1) = u ∧ (⇑x.2) = v := by
  have a : TailsAndChart.Regular P u :=
    ⟨d.hu.pos,d.hu.diff,d.hu.bound,d.hu.source.integ,d.hu.source.variation⟩
  have b : TailsAndChart.Regular Q v :=
    ⟨d.hv.pos,d.hv.diff,d.hv.bound,d.hv.source.integ,d.hv.source.variation⟩
  exact ⟨(⟨⟨u,a.diff.continuous⟩,a.cocompact d.hu.exponent⟩,
    ⟨⟨v,b.diff.continuous⟩,b.cocompact d.hv.exponent⟩),rfl,rfl⟩

theorem sup_conv {M : ℝ} (q : 0 < Q) (_m : 0 < M) (i : Integrable G)
    (e : ∀ t, u t = ∫ s, G (t-s) * v s ^ Q)
    (pu : ∀ t, 0 < u t) (pv : ∀ t, 0 < v t) (hv : ∀ t, v t ≤ M) (t : ℝ) :
    u t ≤ (∫ s, ‖G s‖) * M^Q := by
  have h : Integrable (fun s => G (t-s) * v s ^ Q) := by
    by_contra bad
    exact (pu t).ne' ((e t).trans (integral_undef bad))
  rw [e,←integral_sub_left_eq_self (fun s => ‖G s‖) volume t,←integral_mul_const]
  refine integral_mono h ((i.norm.comp_sub_left t).mul_const _) fun s => ?_
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (pv s).le (hv _) q.le)
    (Real.rpow_nonneg (pv s).le _) (norm_nonneg _)

theorem row_modulus {M : ℝ} (pm : 0 < M) (i : Integrable G) {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > 0, ∀ u f : ℝ → ℝ, Measurable f → (∀ t, |f t| ≤ M) →
      (∀ t, u t = ∫ s, G (t-s) * f s) → ∀ x y, |x-y| < δ → |u x-u y| < ε := by
  have k := (MovingPlanes.translate_kernel i).const_mul M
  rw [mul_zero] at k
  obtain ⟨δ,p,r⟩ := Metric.eventually_nhds_iff.mp (k.eventually (gt_mem_nhds pe))
  refine ⟨δ,p,?_⟩
  intro u f m b e x y xy
  refine (convolution_diff_le pm.le i m.aestronglyMeasurable b e x y).trans_lt ?_
  simpa only [Real.norm_eq_abs] using r (y := x-y) (by simpa [Real.dist_eq] using xy)

variable (h : Strip n α a b ω P Q)

include h in
theorem Strip.capV : 0 < cap n ω Q P :=
  rpow_pos_of_pos (mul_pos h.coeff (rpow_pos_of_pos h.coeff _)) _

include h in
theorem Strip.lagL : Integrable (lag n α a b ω) :=
  (lag_int h.hp h.ho h.hb h.ha).const_mul _

include h in
theorem Strip.hit :
    ∃ δ > 0, ∀ u v, Sol n α a b ω P Q u v → ∃ t, δ ≤ u t := by
  let G := lag n α a b ω
  let I := 1 + ∫ s, ‖G s‖
  have pi : 0 < I := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => norm_nonneg _)
  let c := I ^ (-(1+Q)/(P*Q-1))
  have pc : 0 < c := rpow_pos_of_pos pi _
  refine ⟨c/2,half_pos pc,?_⟩
  intro u v d
  let U := sSup (range u)
  let V := sSup (range v)
  have ub : BddAbove (range u) := ⟨cap n ω P Q,by rintro _ ⟨x,rfl⟩; exact (h.maxima d x).1⟩
  have vb : BddAbove (range v) := ⟨cap n ω Q P,by rintro _ ⟨x,rfl⟩; exact (h.maxima d x).2⟩
  have u₁ (t) : u t ≤ U := le_csSup ub (mem_range_self t)
  have v₁ (t) : v t ≤ V := le_csSup vb (mem_range_self t)
  have pu := (d.hu.pos 0).trans_le (u₁ _)
  have pv := (d.hv.pos 0).trans_le (v₁ _)
  have j := h.joint d
  have l : U ≤ I * V^Q := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (sup_conv h.q pv h.lagL j.left j.pu j.pv v₁ x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (rpow_pos_of_pos pv _).le)
  have r : V ≤ I * U^P := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have b : ∀ s, v s = ∫ t, G (-(s-t)) * u t ^ P := by
      simp only [neg_sub]; exact j.right
    have w := sup_conv (G:=fun z => G (-z)) h.p pu h.lagL.comp_neg b j.pv j.pu u₁ x
    rw [integral_neg_eq_self (fun z => ‖G z‖)] at w
    exact w.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (rpow_pos_of_pos pu _).le)
  have e : c ≤ U := (MorseCompactness.sup_lower_bound h.p h.q h.pq pi pu pv l r).1
  by_contra! hn
  have s : U ≤ c/2 := csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact (hn x).le)
  linarith


include h in
theorem Strip.vanishing {E δ : ℝ} (pe : 0 < E) (pd : 0 < δ) {ε : ℝ} (pε : 0 < ε) :
    ∃ r > 0, ∀ u v, Sol n α a b ω P Q u v → δ ≤ u 0 → Joint.S P u ≤ E →
      ∀ t, r ≤ |t| → u t ≤ ε ∧ v t ≤ ε := by
  obtain ⟨F,_,R,pR,t⟩ := h.uniform_tails pe pd
  have l : Tendsto (fun x => F * exp (-(a*Q/2)*(x-R)) * cap n ω P Q) atTop (𝓝 0) := by
    have z := Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right _ (-R)
      tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos (mul_pos h.ha h.q))))
    simpa [sub_eq_add_neg] using (z.const_mul F).mul_const (cap n ω P Q)
  obtain ⟨r,k⟩ := eventually_atTop.1 (l.eventually
    (gt_mem_nhds (lt_min pε (mul_pos h.coeff (rpow_pos_of_pos pε Q)))))
  refine ⟨max R r,pR.trans_le (le_max_left _ _),?_⟩
  intro u v d z e s hs
  have m := (t u v d z e s ((le_max_left _ _).trans hs)).trans_lt
    (k _ ((le_max_right _ _).trans hs))
  refine ⟨(lt_min_iff.mp m).1.le,?_⟩
  have p := (row_lower h.hp h.ho h.hb h.ha h.hw h.hQ d.hv d.hu.pos d.dv d.left s).trans_lt
    (lt_min_iff.mp m).2
  exact (lt_of_not_ge fun w => p.not_ge
    (mul_le_mul_of_nonneg_left (rpow_le_rpow pε.le w h.q.le) h.coeff.le)).le

include h in
theorem Strip.modulus {ε : ℝ} (pε : 0 < ε) :
    ∃ δ > 0, ∀ u v, Sol n α a b ω P Q u v → ∀ x y, |x-y| < δ →
      |u x-u y| < ε ∧ |v x-v y| < ε := by
  obtain ⟨δ,p,r⟩ := row_modulus (rpow_pos_of_pos h.capV Q) h.lagL pε
  obtain ⟨δ',p',r'⟩ := row_modulus (G:=fun s => lag n α a b ω (-s))
    (rpow_pos_of_pos h.cap_pos P) h.lagL.comp_neg pε
  refine ⟨min δ δ',lt_min p p',?_⟩
  intro u v d x y xy
  obtain ⟨l,m⟩ := lt_min_iff.mp xy
  have j := h.joint d
  refine ⟨r u _ (j.mv.pow_const Q) ?_ j.left x y l,
    r' v _ (j.mu.pow_const P) ?_ ?_ x y m⟩
  · intro t
    rw [abs_of_pos (rpow_pos_of_pos (j.pv t) _)]
    exact rpow_le_rpow (j.pv _).le (h.maxima d _).2 h.q.le
  · intro t
    rw [abs_of_pos (rpow_pos_of_pos (j.pu t) _)]
    exact rpow_le_rpow (j.pu _).le (h.maxima d _).1 h.p.le
  · simp only [neg_sub]
    exact j.right

theorem zero_norm {B : ℝ} (f : ZeroAtInftyContinuousMap ℝ ℝ) (p : 0 ≤ B)
    (b : ∀ x, |f x| ≤ B) : ‖f‖ ≤ B := by
  rw [← dist_zero_right,← ZeroAtInftyContinuousMap.isometry_toBCF.dist_eq,
    BoundedContinuousFunction.dist_le p]
  intro x
  change |f x - 0| ≤ B
  simpa using b x

include h in
theorem Strip.precompact {E δ : ℝ} (pe : 0 < E) (pd : 0 < δ) :
    IsCompact (closure {z : Fields | Sol n α a b ω P Q z.1 z.2 ∧
      δ ≤ z.1 0 ∧ Joint.S P z.1 ≤ E}) := by
  apply MorseCompactness.isCompact_closure_zeroAtInfty_prod
  · let B := max (cap n ω P Q) (cap n ω Q P)
    have pb : 0 ≤ B := h.cap_pos.le.trans (le_max_left _ _)
    refine ⟨B,?_⟩
    rintro z ⟨d,_,_⟩
    exact ⟨zero_norm z.1 pb (fun x => by rw [abs_of_pos (d.hu.pos x)]
                                         exact (h.maxima d x).1.trans (le_max_left _ _)),
      zero_norm z.2 pb (fun x => by rw [abs_of_pos (d.hv.pos x)]
                                    exact (h.maxima d x).2.trans (le_max_right _ _))⟩
  · intro ε p
    obtain ⟨c,b,e⟩ := h.modulus p
    exact ⟨c,b,fun z hz => e z.1 z.2 hz.1⟩
  · intro ε p
    obtain ⟨r,b,k⟩ := h.vanishing pe pd p
    refine ⟨r,b,?_⟩
    rintro z ⟨d,e,l⟩ t ht
    rw [abs_of_pos (d.hu.pos t),abs_of_pos (d.hv.pos t)]
    exact k _ _ d e l t ht

end Localized

section LimitRows
open TailsAndChart (Fields)
variable {n : ℕ} {α a b ω P Q : ℝ} {δ E τ : ℝ}

theorem limit_conv_eq {G : ℝ → ℝ} {u v : ℕ → ℝ → ℝ} {U V : ℝ → ℝ} {M : ℝ}
    (q : 0 < Q) (i : Integrable G)
    (eq : ∀ k t, u k t = ∫ s, G (t-s) * v k s^Q)
    (meas : ∀ k, Measurable (v k)) (pv : ∀ k t, 0 < v k t) (b : ∀ k t, v k t ≤ M)
    (lu : ∀ t, Tendsto (fun k => u k t) atTop (𝓝 (U t)))
    (lv : ∀ t, Tendsto (fun k => v k t) atTop (𝓝 (V t))) (t : ℝ) :
    U t = ∫ s, G (t-s) * V s^Q := by
  have j := i.comp_sub_left t
  simp_rw [eq] at lu
  refine tendsto_nhds_unique (lu t)
    (tendsto_integral_of_dominated_convergence (fun s => ‖G (t-s)‖ * M^Q)
      (fun k => j.aestronglyMeasurable.mul ((meas k).pow_const _).aestronglyMeasurable)
      (j.norm.mul_const _) (fun k => ae_of_all _ fun s => ?_) (ae_of_all _ fun s => ?_))
  · rw [norm_mul,Real.norm_of_nonneg (rpow_pos_of_pos (pv _ _) _).le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (pv k s).le (b _ _) q.le) (norm_nonneg _)
  · exact ((Real.continuousAt_rpow_const _ Q (Or.inr q.le)).tendsto.comp
      (lv s)).const_mul _

def reduced (n : ℕ) (α a b ω P Q : ℝ) : TailsAndChart.Cylinder :=
  ⟨a,b,P,Q,lag n α a b ω⟩

variable (h : Strip n α a b ω P Q)

include h in
theorem Strip.limit_rows {x : ℕ → Fields} {z : Fields} (pd : 0 < δ)
    (d : ∀ i, Sol n α a b ω P Q (x i).1 (x i).2) (zero : ∀ i, δ ≤ (x i).1 0)
    (l : Tendsto x atTop (𝓝 z)) : RadialRows (reduced n α a b ω P Q) (TailsAndChart.fields z) := by
  have lu (t : ℝ) : Tendsto (fun i => (x i).1 t) atTop (𝓝 (z.1 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto.comp l)).tendsto_at t
  have lv (t : ℝ) : Tendsto (fun i => (x i).2 t) atTop (𝓝 (z.2 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_snd.tendsto.comp l)).tendsto_at t
  have pu := pd.trans_le (ge_of_tendsto (lu 0) (Eventually.of_forall zero))
  have pv : 0 < z.2 0 := by
    refine (mul_pos h.coeff (rpow_pos_of_pos pu P)).trans_le ?_
    exact le_of_tendsto_of_tendsto
      (((Real.continuousAt_rpow_const _ P (Or.inr h.p.le)).tendsto.comp (lu 0)).const_mul _)
      (lv 0) (Eventually.of_forall fun i =>
        row_lower h.hp h.ho h.ha h.hb h.hw h.hP (d i).hu (d i).hv.pos (d i).du (d i).right 0)
  have pv' (t : ℝ) : 0 < z.2 t := by
    have e := le_of_tendsto_of_tendsto (lv 0)
      ((lv t).const_mul (factor n α a b P * exp (rate b a (0-t))))
      (Eventually.of_forall fun i => h.translated (d i) 0 t)
    exact pos_of_mul_pos_right (pv.trans_le e) (mul_pos (factor_pos ..) (exp_pos _)).le
  have pu' (t : ℝ) : 0 < z.1 t := by
    refine (mul_pos h.coeff (rpow_pos_of_pos (pv' t) Q)).trans_le ?_
    exact le_of_tendsto_of_tendsto
      (((Real.continuousAt_rpow_const _ Q (Or.inr h.q.le)).tendsto.comp (lv t)).const_mul _)
      (lu t) (Eventually.of_forall fun i =>
        row_lower h.hp h.ho h.hb h.ha h.hw h.hQ (d i).hv (d i).hu.pos (d i).dv (d i).left t)
  have eu := zero_at_infty z.1
  have ev := zero_at_infty z.2
  rw [cocompact_eq_atBot_atTop,tendsto_sup] at eu ev
  refine ⟨⟨pu',z.1.continuous,⟨cap n ω P Q,fun t => le_of_tendsto (lu t)
    (Eventually.of_forall fun i => (h.maxima (d i) t).1)⟩,eu.2⟩,
    ⟨pv',z.2.continuous,⟨cap n ω Q P,fun t => le_of_tendsto (lv t)
    (Eventually.of_forall fun i => (h.maxima (d i) t).2)⟩,ev.2⟩,eu.1,ev.1,?_,?_,?_⟩
  · intro t s ts
    exact le_of_tendsto_of_tendsto (lu s) ((lu t).const_mul (exp (a*(s-t))))
      (Eventually.of_forall fun i => (d i).du t s ts)
  · intro t s ts
    exact le_of_tendsto_of_tendsto (lv s) ((lv t).const_mul (exp (b*(s-t))))
      (Eventually.of_forall fun i => (d i).dv t s ts)
  · have j (i) := h.joint (d i)
    apply Prod.ext
    · ext t
      have e := limit_conv_eq h.q h.lagL (fun i => (j i).left) (fun i => (j i).mv)
        (fun i => (j i).pv) (fun i t => (h.maxima (d i) t).2) lu lv t
      simp only [TailsAndChart.T,reduced,TailsAndChart.fields,TailsAndChart.conv,
        zero_mul,exp_zero,one_mul]
      rw [e,←integral_sub_left_eq_self (fun s => lag n α a b ω (t-s) * z.2 s ^ Q) volume t]
      simp only [sub_sub_cancel]
    · ext t
      have e := limit_conv_eq (G:=fun z => lag n α a b ω (-z)) h.p h.lagL.comp_neg
        (fun i => by simp only [neg_sub]; exact (j i).right) (fun i => (j i).mu)
        (fun i => (j i).pu) (fun i t => (h.maxima (d i) t).1) lv lu t
      simp only [neg_sub] at e
      simp only [TailsAndChart.T,reduced,TailsAndChart.fields,TailsAndChart.convRev]
      rw [e,←integral_add_left_eq_self (fun s => lag n α a b ω (s-t) * z.1 s ^ P) t]
      simp only [add_sub_cancel_left]

end LimitRows

section Preservation
open scoped InnerProduct
open SecantSpectrum (shift shift_norm shift_cancel shift_ae)
variable {T A : Op} {K : Kernel} {τ : ℝ} {m : ℕ}

def shiftIso (s : ℝ) : Line ≃ₗᵢ[ℝ] Line where
  toFun := shift s
  invFun := shift (-s)
  left_inv := shift_cancel s
  right_inv x := by simpa using shift_cancel (-s) x
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := shift_norm s

theorem translated_rep (s : ℝ) (h : Riesz.Represents T K) :
    Riesz.Represents ((isoCLM (shiftIso s)).comp (T.comp (isoCLM (shiftIso s).symm)))
      (fun t y => K (t+s) (y+s)) := by
  intro f
  let g := shift (-s) f
  have e := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae (shift_ae (-s) f)
  filter_upwards [(measurePreserving_add_right volume s).quasiMeasurePreserving.ae (h g),
    shift_ae s (T g)] with t ht i
  have a : (fun y => K (t+s) (y+s) * g (y+s)) =ᵐ[volume]
      fun y => K (t+s) (y+s) * f y := by
    filter_upwards [e] with y hy
    have r : g (y+s) = f y := by simpa using hy
    rw [r]
  refine ⟨(ht.1.comp_add_right s).congr a,?_⟩
  exact i.trans (ht.2.trans ((integral_add_right_eq_self
    (fun y => K (t+s) y * g y) s).symm.trans (integral_congr_ae a)))

theorem shifted_singular (s : ℝ) (h : Riesz.Represents T K)
    (j : Riesz.Represents A (fun t y => K (y+s) (t+s)))
    (mk : Measurable (Function.uncurry K)) (pk : ∀ x y, 0 ≤ K x y) :
    A.singularValue m = T.singularValue m := by
  let L := (isoCLM (shiftIso s)).comp (T.comp (isoCLM (shiftIso s).symm))
  have r : Riesz.Represents L (fun t y => K (t+s) (y+s)) := translated_rep s h
  have b : L† = A := by
    ext1 f
    exact transpose_ground r (mk.comp (show Measurable (fun p : ℝ × ℝ => (p.1+s,p.2+s))
      by fun_prop)) (fun _ _ => pk _ _) ((j f).mono fun _ e => e.2)
  rw [←b,adjoint_numbers]
  exact singularValue_unitary_conj (shiftIso s) (shiftIso s) T m

theorem finite_index_of_le (b : (T.singularValue m : ℝ) ≤ τ) :
    ∃ k ≤ m, Index T τ k := by
  classical
  have e : ∃ j : ℕ, (T.singularValue j : ℝ) ≤ τ := ⟨m,b⟩
  exact ⟨Nat.find e,Nat.find_min' e b,fun _ h => lt_of_not_ge (Nat.find_min e h),
    Nat.find_spec e⟩

theorem index_limit {S : ℕ → Op} (l : Tendsto S atTop (𝓝 A))
    (h : ∀ i, ((S i).singularValue m : ℝ) ≤ τ) : ∃ k ≤ m, Index A τ k := by
  have v := (ContinuousLinearMap.continuous_singularValue m).continuousAt.tendsto.comp l
  exact finite_index_of_le (m:=m) (le_of_tendsto
    (NNReal.continuous_coe.continuousAt.tendsto.comp v) (Eventually.of_forall h))

end Preservation


section IndexCompactness
open TailsAndChart (Fields)
variable {n : ℕ} {α a b ω P Q : ℝ} {δ E τ : ℝ}

private theorem exp_row {a : ℝ} (ha : 0 < a) (C p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun t : ℝ => (C * exp (-a*|t|))^2 * |t|^p) := by
  let G := fun t : ℝ => (C * exp (-a*|t|))^2 * |t|^p
  have i : IntegrableOn G (Ioi 0) := by
    have j := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := 2*a)
      (by linarith) zero_lt_one (by positivity)
    refine (j.const_mul (C^2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    dsimp [G]
    rw [abs_of_pos ht,Real.rpow_one,mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,
      show 2*(-a*t) = -(2*a)*t by ring]
    ring
  have j : IntegrableOn G (Iio 0) := by
    have h : IntegrableOn G (Ioi (-0)) := by simpa
    simpa [G] using h.comp_neg_Iio
  have k := (integrableOn_Iic_iff_integrableOn_Iio).mpr j
  simpa only [Iic_union_Ioi,integrableOn_univ] using k.union i


def expEnvelope {w : ℝ → ℝ} (m : Measurable w) (i : Integrable w) (p : ∀ z, 0 ≤ w z)
    {C r : ℝ} (pc : 0 < C) (pr : 0 < r) : Envelope where
  E t := C * exp (-r*|t|)
  w z := w (-z)
  C := C
  nn _ := by positivity
  bound t := mul_le_of_le_one_right pc.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pr.le) (abs_nonneg _)))
  lag z := p (-z)
  em := by fun_prop
  wm := m.comp measurable_neg
  ei := by simpa using exp_row pr C 0 le_rfl
  si := by simpa using exp_row pr C 1 zero_le_one
  wi := i.comp_neg

variable (h : Strip n α a b ω P Q)

include h in
theorem Strip.localized (pe : 0 < E) (pd : 0 < δ) {r : ℝ} (pr : 0 < r) :
    ∃ C > 0, ∃ k > 0, ∀ u v, Sol n α a b ω P Q u v → δ ≤ u 0 → Joint.S P u ≤ E →
      ∀ t, u t ^ r ≤ C * exp (-k*|t|) := by
  let c := a*Q/2
  have pc : 0 < c := half_pos (mul_pos h.ha h.q)
  obtain ⟨F,f,R,_,W⟩ := h.uniform_tails pe pd
  have pf := zero_lt_one.trans_le f
  have pm := h.cap_pos
  let L := F * cap n ω P Q * exp (c*R)
  have pl : 0 < L := by unfold L; positivity
  refine ⟨L^r,rpow_pos_of_pos pl _,c*r,mul_pos pc pr,?_⟩
  intro u v d z e t
  have le : u t ≤ L * exp (-c*|t|) := by
    unfold L
    rw [mul_assoc,←exp_add,show c*R + -c*|t| = -c*(|t|-R) by ring]
    rcases le_total R |t| with l | l
    · rw [mul_right_comm]
      exact W _ _ d z e t l
    · exact (h.maxima d t).1.trans ((le_mul_of_one_le_left pm.le f).trans
        (le_mul_of_one_le_right (mul_pos pf pm).le <| one_le_exp_iff.mpr
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pc.le) (sub_nonpos.mpr l))))
  refine (rpow_le_rpow (d.hu.pos t).le le pr.le).trans_eq ?_
  rw [Real.mul_rpow pl.le (exp_pos _).le,←exp_mul,show -c*|t| * r = -(c*r)*|t| by ring]

def linearized (n : ℕ) (α a b ω P Q : ℝ) (x : Fields) : Kernel :=
  Function.swap (adjKernel P Q x.1 x.2 (lag n α a b ω))

include h in
theorem Strip.dominate (pe : 0 < E) (pd : 0 < δ) :
    ∃ env : Envelope, ∀ x : Fields, Sol n α a b ω P Q x.1 x.2 → δ ≤ x.1 0 →
      Joint.S P x.1 ≤ E → Dominated env (linearized n α a b ω P Q x) := by
  obtain ⟨C,pc,k,pk,W⟩ := h.localized pe pd h.kpos
  obtain ⟨m,i,p⟩ := h.majorant
  refine ⟨expEnvelope m i p pc pk,?_⟩
  intro x d z e
  refine ⟨(h.joint d).measK.comp measurable_swap,?_⟩
  intro t s
  refine (h.bound d s t).trans (mul_le_mul (W _ _ d z e t) ?_ (p _) (mul_pos pc (exp_pos _)).le)
  change _ ≤ major n α a b ω P Q (-(t-s)) + _
  rw [neg_sub]
  exact le_add_of_nonneg_right (norm_nonneg _)

include h in
theorem Strip.strong {x : ℕ → Fields} {z : Fields} (pe : 0 < E) (pd : 0 < δ)
    (d : ∀ i, Sol n α a b ω P Q (x i).1 (x i).2) (zero : ∀ i, δ ≤ (x i).1 0)
    (en : ∀ i, Joint.S P (x i).1 ≤ E) (l : Tendsto x atTop (𝓝 z)) :
    RadialRows (reduced n α a b ω P Q) (TailsAndChart.fields z) ∧
      Tendsto (fun i => Joint.S P (x i).1) atTop (𝓝 (Joint.S P z.1)) ∧
      ∃ (T : ℕ → Op) (A : Op), (∀ i, Riesz.Represents (T i) (linearized n α a b ω P Q (x i))) ∧
        Riesz.Represents A (linearized n α a b ω P Q z) ∧ Tendsto T atTop (𝓝 A) ∧
        IsCompactOperator A := by
  have r := h.limit_rows pd d zero l
  have lu (t : ℝ) : Tendsto (fun i => (x i).1 t) atTop (𝓝 (z.1 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto.comp l)).tendsto_at t
  have lv (t : ℝ) : Tendsto (fun i => (x i).2 t) atTop (𝓝 (z.2 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_snd.tendsto.comp l)).tendsto_at t
  refine ⟨r,?_,?_⟩
  · obtain ⟨C,_,k,pk,W⟩ := h.localized pe pd (add_pos h.p zero_lt_one)
    have i : Integrable (fun t : ℝ => C * exp (-k*|t|)) := by
      refine ((shape_integrable pk pk).const_mul C).congr (ae_of_all _ fun t => ?_)
      change C * shape k k t = _
      rw [shape,show k*min t 0 - k*max t 0 = -k*|t| by
        rcases le_total t 0 with g | g
        · rw [min_eq_left g,max_eq_right g,abs_of_nonpos g]; ring
        rw [min_eq_right g,max_eq_left g,abs_of_nonneg g]; ring]
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (energy_int (d j).hu).aestronglyMeasurable) i
      (fun j => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · rw [Real.norm_of_nonneg (rpow_pos_of_pos ((d j).hu.pos t) _).le]
      exact W _ _ (d j) (zero j) (en j) t
    · exact (Real.continuousAt_rpow_const _ _ (Or.inl (r.u.pos t).ne')).tendsto.comp (lu t)
  · obtain ⟨env,H⟩ := h.dominate pe pd
    have dom (j) := H _ (d j) (zero j) (en j)
    have k (t s : ℝ) : Tendsto (fun j => linearized n α a b ω P Q (x j) t s)
        atTop (𝓝 (linearized n α a b ω P Q z t s)) := by
      have f := (Real.continuousAt_rpow_const _ ((P-1)/2) (Or.inl (r.u.pos t).ne')).tendsto.comp
        (lu t)
      have g := (Real.continuousAt_rpow_const _ ((Q-1)/2) (Or.inl (r.v.pos s).ne')).tendsto.comp
        (lv s)
      exact (f.mul_const (lag n α a b ω (t-s))).mul g
    have a : Dominated env (linearized n α a b ω P Q z) :=
      ⟨measurable_of_tendsto_metrizable (fun j => (dom j).1)
        (tendsto_pi_nhds.mpr fun y => k y.1 y.2),fun t s => le_of_tendsto (k t s).norm
          (Eventually.of_forall fun j => (dom j).2 t s)⟩
    exact ⟨fun i => (dom i).operator,a.operator,fun i => (dom i).representation,a.representation,
      envelope_limit dom a (fun i => (dom i).representation) a.representation k⟩


include h in
/-- A uniform bound on the threshold count suffices, with translations
chosen separately for each member. Both fields converge in sup norm,
energies converge, and the conjugated operators converge in operator norm. -/
theorem Strip.bounded_index_compactness {u v : ℕ → ℝ → ℝ} {m : ℕ}
    (p : 0 < τ) (lt : τ < 1) (sol : ∀ i, Sol n α a b ω P Q (u i) (v i))
    (bounded : ∀ i, ∃ (T : Op) (k : ℕ),
      Riesz.Represents T (adjKernel P Q (u i) (v i) (lag n α a b ω)) ∧ Index T τ k ∧ k ≤ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (s : ℕ → ℝ) (x : ℕ → Fields) (z : Fields),
      (∀ i t, (x i).1 t = u (φ i) (t+s i) ∧ (x i).2 t = v (φ i) (t+s i)) ∧
      Tendsto x atTop (𝓝 z) ∧ RadialRows (reduced n α a b ω P Q) (TailsAndChart.fields z) ∧
      Tendsto (fun i => Joint.S P (u (φ i))) atTop (𝓝 (Joint.S P z.1)) ∧
      ∃ (T : ℕ → Op) (A : Op), (∀ i, Riesz.Represents (T i) (linearized n α a b ω P Q (x i))) ∧
        Riesz.Represents A (linearized n α a b ω P Q z) ∧ Tendsto T atTop (𝓝 A) ∧
        IsCompactOperator A ∧ ∃ k ≤ m, Index A τ k := by
  obtain ⟨A,_,c⟩ := h.uniform_cost p
  let C := 8 * Cost n α a b ω P Q / (1 - τ^2)
  have pc : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) h.cost_nn) (by nlinarith)
  let E := C*m+1
  have pe : 0 < E := by unfold E; positivity
  have en (i) : Joint.S P (u i) ≤ E := by
    obtain ⟨T,k,r,idx,km⟩ := bounded i
    have j := h.joint (sol i)
    have g := (Secant.index_energy (j.index_pos r lt idx) j.positive h.cost_nn p lt
      (h.cut (sol i) r idx) le_rfl (c _ _ (sol i) T r k idx.high)).1
    exact g.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr km) pc).trans
      (le_add_of_nonneg_right zero_le_one))
  obtain ⟨δ,pd,hit⟩ := h.hit
  choose s hs using fun i => hit _ _ (sol i)
  choose w hu hv using fun i => ((sol i).shift (s i)).fields
  have d (i) : Sol n α a b ω P Q (w i).1 (w i).2 := by
    rw [hu i,hv i]
    exact (sol i).shift (s i)
  have eq (i) : Joint.S P (w i).1 = Joint.S P (u i) := by
    rw [hu i,Joint.S,Joint.S]
    exact integral_add_right_eq_self (fun t => u i t ^ (P+1)) (s i)
  have z0 (i) : δ ≤ (w i).1 0 := by simp only [hu i,zero_add]; exact hs i
  have e (i) : Joint.S P (w i).1 ≤ E := (eq i).trans_le (en i)
  obtain ⟨z,_,φ,mono,l⟩ := (h.precompact pe pd).tendsto_subseq (x := w)
    (fun i => subset_closure ⟨d i,z0 i,e i⟩)
  obtain ⟨r,en',op⟩ := h.strong pe pd (x := w ∘ φ) (fun i => d (φ i))
    (fun i => z0 (φ i)) (fun i => e (φ i)) l
  obtain ⟨S,B,rep,wB,t,cB⟩ := op
  have bound (i : ℕ) : ((S i).singularValue m : ℝ) ≤ τ := by
    obtain ⟨T,k,rT,idx,km⟩ := bounded (φ i)
    have k1 : Riesz.Represents (S i) (fun t y =>
        adjKernel P Q (u (φ i)) (v (φ i)) (lag n α a b ω) (y+s (φ i)) (t+s (φ i))) := by
      have p1 := rep i
      simp only [Function.comp_apply,linearized,hu,hv] at p1
      simp only [adjKernel,weight,add_sub_add_right_eq_sub]
      exact p1
    have J := h.joint (sol (φ i))
    rw [shifted_singular (s (φ i)) rT k1 J.measK J.pk]
    exact (NNReal.coe_le_coe.mpr (T.antitone_singularValue km)).trans idx.low
  refine ⟨φ,mono,s ∘ φ,w ∘ φ,z,?_,l,r,en'.congr' (Eventually.of_forall fun i => eq (φ i)),
    S,B,rep,wB,t,cB,index_limit t bound⟩
  intro i t
  exact ⟨congrFun (hu (φ i)) t,congrFun (hv (φ i)) t⟩

end IndexCompactness

/-- The margins used for the valleys follow from the critical hyperbola. -/
theorem SphereParams.strip {n : ℕ} {α : ℝ} {p : TailsAndChart.Cylinder}
    (h : SphereParams n α p) (small : p.Q ≤ 1) :
    Strip n α p.A p.B ((SecantSpectrum.surface n).real univ) p.P p.Q := by
  have e : p.B * p.Q - p.A = α := by linear_combination h.bQ - h.ab
  have f : p.A * p.P - p.B = α := by linear_combination h.aP - h.ab
  have b : p.A < p.B * p.Q := sub_pos.mp (e.symm ▸ h.hp)
  refine ⟨h.hp,h.ho,h.ha,h.hb,h.hw,h.aP,h.bQ,h.pp,h.pq,h.product,
    sub_pos.mp (f.symm ▸ h.hp),b,?_,small⟩
  exact lt_of_le_of_lt (mul_le_of_le_one_right h.ha.le small)
    (b.trans_le (mul_le_of_le_one_right h.hb.le small))

theorem SphereParams.threshold {n : ℕ} {α : ℝ} {p : TailsAndChart.Cylinder}
    (h : SphereParams n α p) :
    (Real.sqrt (p.P*p.Q))⁻¹ ∈ Ioo (0:ℝ) 1 := by
  have a : 1 < Real.sqrt (p.P*p.Q) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h.product
  exact ⟨inv_pos.mpr (zero_lt_one.trans a),inv_lt_one_of_one_lt₀ a⟩

/-! ## Compatibility with physical paths -/

section Spectra
open scoped InnerProduct
open TailsAndChart (Raw Fields Regular RadialLaw firstMarginal score_inner score_ae)
variable {n : ℕ} {α : ℝ} {D D' : Global.RadialData} {p : TailsAndChart.Cylinder} {Z : Raw}

theorem marginal_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] {M P : ℝ}
    {u : ℝ → ℝ} (hu : Regular P u) (pm : 0 < M) (eq : μ = firstMarginal u P M) :
    M = ∫ t, u t ^ (P+1) := by
  have a := score_inner hu pm eq (Riesz.unitFn μ) (Riesz.unitFn μ)
  have b := score_ae (R := fun r => Riesz.unitFn μ r = 1) hu pm eq Riesz.unit_ae
  rw [Riesz.unit_inner,integral_congr_ae (Riesz.unit_ae (μ:=μ)),integral_const,
    probReal_univ,smul_eq_mul,mul_one,mul_one] at a
  refine a.trans (integral_congr_ae ?_)
  filter_upwards [b] with t ht
  rw [ht,one_mul,mul_one]; rfl

private theorem data_congr (hμ : D.μ = D'.μ) (hν : D.ν = D'.ν)
    (k : ∀ᵐ x ∂D.μ, ∀ᵐ y ∂D.ν, D.K x y = D'.K x y) :
    D.second = D'.second ∧ D.third = D'.third := by
  cases D with
  | mk μ ν p q a b s t u v K r e T m c f =>
    cases D' with
    | mk μ' ν' p' q' a' b' s' t' u' v' K' r' e' T' m' c' f' =>
      change μ = μ' at hμ
      change ν = ν' at hν
      subst μ' ν'
      have eq : T = T' := representsGen_eq (representsGen_congr_ae f k) f'
      subst T'
      exact ⟨rfl,rfl⟩

/-- Normalization and both spectral values are independent of the choice
of a representative kernel on the diagonal. -/
theorem same_spectrum (h : Regular p.P Z.1) (L : RadialLaw D p Z) (J : RadialLaw D' p Z) :
    D.second = D'.second ∧ D.third = D'.third := by
  let _ := D.probμ
  let _ := D'.probμ
  let _ := D.atomν
  have e : L.M = J.M :=
    (marginal_mass h L.pos L.left).trans (marginal_mass h J.pos J.left).symm
  refine data_congr (by rw [L.left,J.left,e]) (by rw [L.right,J.right,e]) ?_
  filter_upwards [D.suppμ] with x hx
  filter_upwards [D.suppν,D.ν.ae_ne x] with y hy hn
  have ne : log x ≠ log y := fun h => hn (log_injOn_pos hy hx h.symm)
  have a := L.kernel _ _ ne
  have b := J.kernel _ _ ne
  rw [exp_log hx,exp_log hy,e] at a
  rw [exp_log hx,exp_log hy] at b
  exact a.trans b.symm

/-- Unweighted parameters at a prescribed decay rate. -/
def terminal (n : ℕ) (α a b : ℝ) (hn : 1 ≤ (n:ℝ)) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < α) (e : a+b = (n:ℝ)-α) : Global.Exponents n where
  α := α
  β := 0
  γ := 0
  p := n / ((n:ℝ)-a)
  r := n / ((n:ℝ)-b)
  admissible := by
    have pn : 0 < (n:ℝ) := by linarith
    have x : 0 < (n:ℝ)-a := by linarith
    have y : 0 < (n:ℝ)-b := by linarith
    have p : 1 < (n:ℝ) / ((n:ℝ)-a) := (one_lt_div x).mpr (by linarith)
    have q : 1 < (n:ℝ) / ((n:ℝ)-b) := (one_lt_div y).mpr (by linarith)
    refine ⟨hn,hp,by linarith,le_rfl,le_rfl,by simpa,?_,?_,?_⟩
    · rw [one_div,one_div,inv_div,inv_div]
      field_simp
      linarith
    · exact div_pos pn (div_pos (zero_lt_one.trans p) (sub_pos.mpr p))
    · exact div_pos pn (div_pos (zero_lt_one.trans q) (sub_pos.mpr q))

theorem terminal_a {a b : ℝ} (hn : 1 ≤ (n:ℝ)) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < α) (e : a+b = (n:ℝ)-α) :
    (terminal n α a b hn ha hb hp e).a = a := by
  have pn : 0 < (n:ℝ) := by linarith
  have x : 0 < (n:ℝ)-a := by linarith
  rw [Global.Exponents.a,Global.Exponents.P,(Riesz.steinWeiss (terminal n α a b hn ha hb hp e).admissible).a_conj]
  simp only [terminal]
  field_simp
  ring

theorem same_exponents {E F : Global.Exponents n} (l : E.α = F.α)
    (u : E.β = F.β) (v : E.γ = F.γ) (a : E.a = F.a) : E = F := by
  have he := Riesz.steinWeiss E.admissible
  have hf := Riesz.steinWeiss F.admissible
  have b : E.b = F.b := by linarith [show E.a+E.b = (n:ℝ)-E.α+E.β+E.γ from he.sum,
    show F.a+F.b = (n:ℝ)-F.α+F.β+F.γ from hf.sum]
  have pn : (n:ℝ) ≠ 0 := (zero_lt_one.trans_le E.admissible.dim).ne'
  have eq (p q : ℝ) (t : (n:ℝ) / (1/(p-1)+1) = n / (1/(q-1)+1)) : p = q := by
    simp only [div_eq_mul_inv,mul_right_inj' pn,inv_inj,add_left_inj,one_mul,sub_left_inj] at t
    exact t
  have i := eq E.p F.p a
  have j := eq E.r F.r b
  cases E; cases F
  simp only [Global.Exponents.mk.injEq]
  exact ⟨l,u,v,i,j⟩

end Spectra
section Segments
open TailsAndChart (Fields Regular RadialLaw fields fiber)
open Global (Exponents Segment RadialData)
variable {n : ℕ} {α : ℝ}

/-- Compactness and continuity only on a closed segment from the symmetric
exponent to a specified interior point. -/
structure Interior (E : Exponents n) where
  S : Segment → Exponents n
  alpha : ∀ s, (S s).α = E.α
  zero : ∀ s, (S s).β = 0 ∧ (S s).γ = 0
  coord : ∀ s, (S s).a = (1-s.1)*(((n:ℝ)-E.α)/2) + s.1*E.a
  D : Segment → Fields → RadialData
  law : ∀ s x, x ∈ fiber (physicalSystem (S s)) →
    RadialLaw (D s x) (physicalSystem (S s)) (fields x)
  compact : IsCompact (Secant.familyGraph (fun s =>
    {x ∈ fiber (physicalSystem (S s)) | (S s).P*(S s).Q*(D s x).second = 1}))
  cont : ContinuousOn (fun x : Segment × Fields => (S x.1).P*(S x.1).Q*(D x.1 x.2).third)
    (Secant.familyGraph fun s => fiber (physicalSystem (S s)))

namespace Interior
variable {E : Exponents n} (I : Interior E)

def arc : Arc (Segment × Fields) where
  points := Secant.familyGraph (fun s =>
    {x ∈ fiber (physicalSystem (I.S s)) | (I.S s).P*(I.S s).Q*(I.D s x).second = 1})
  pq x := (I.S x.1).P*(I.S x.1).Q
  D x := I.D x.1 x.2
  pos x _ := zero_lt_one.trans (I.S x.1).product
  morse _ h := h.2
  compact := I.compact
  cont := I.cont.mono (fun _ h => h.1)

include I in
theorem mem {F : Exponents n} (a : F.α = E.α) (u : F.β = 0) (v : F.γ = 0)
    (i : F.a ∈ uIcc (((n:ℝ)-E.α)/2) E.a) : ∃ s, I.S s = F := by
  let f := fun t : ℝ => (1-t)*(((n:ℝ)-E.α)/2) + t*E.a
  have g : F.a ∈ uIcc (f 0) (f 1) := by simpa [f]
  obtain ⟨t,r,w⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1)
    (show ContinuousOn f _ from (show Continuous f by unfold f; fun_prop).continuousOn) g
  let s : Segment := ⟨t,by simpa [uIcc_of_le zero_le_one] using r⟩
  exact ⟨s,same_exponents ((I.alpha s).trans a.symm) ((I.zero s).1.trans u.symm)
    ((I.zero s).2.trans v.symm) ((I.coord s).trans w)⟩

include I in
theorem covers {F : Exponents n} (a : F.α = E.α) (u : F.β = 0) (v : F.γ = 0)
    (i : F.a ∈ uIcc (((n:ℝ)-E.α)/2) E.a)
    {x : Fields} (hx : x ∈ fiber (physicalSystem F)) (h : Regular F.P x.1)
    {D : RadialData} (L : RadialLaw D (physicalSystem F) (fields x))
    (e : F.P*F.Q*D.second = 1) : F.P*F.Q*D.third ∈ I.arc.values := by
  obtain ⟨s,rfl⟩ := I.mem a u v i
  obtain ⟨b,c⟩ := same_spectrum h L (I.law s x hx)
  exact ⟨(s,x),⟨hx,by rwa [b] at e⟩,congrArg (_ * ·) c.symm⟩

end Interior

theorem middle {C : ℝ} (hn : 1 ≤ (n:ℝ)) (hl : α < n) :
    ∃ d > 0, d < ((n:ℝ)-α)/2 ∧ ∀ F : Exponents n, F.α = α → F.β = 0 → F.γ = 0 →
      max F.P F.Q < C → d ≤ F.a ∧ F.a ≤ (n:ℝ)-α-d := by
  have pn := zero_lt_one.trans_le hn
  let A := max C 1 + 1
  have pa : 0 < A := add_pos (zero_lt_one.trans_le (le_max_right _ _)) zero_lt_one
  let d := min (((n:ℝ)-α)/4) ((n:ℝ) / A)
  have pd : 0 < d := lt_min (by linarith) (div_pos pn pa)
  refine ⟨d,pd,(min_le_left _ _).trans_lt (by linarith),?_⟩
  intro F fa fb fg bound
  have j := Riesz.steinWeiss F.admissible
  have k : F.a + F.b = (n:ℝ)-α := by
    have t : F.a + F.b = (n:ℝ)-F.α+F.β+F.γ := j.sum
    simpa [fa,fb,fg] using t
  have b : d ≤ F.b :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left pn.le (add_pos j.Q_pos zero_lt_one)
      (add_le_add_left ((le_max_right _ _).trans (bound.le.trans (le_max_left _ _))) _))
  refine ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_left pn.le
    (add_pos j.P_pos zero_lt_one) ?_),by linarith⟩
  exact add_le_add_left ((le_max_left _ _).trans (bound.le.trans (le_max_left _ _))) _

/-- The normalized physical branch, allowing every choice of a radial
law and every decreasing Morse-one solution. -/
def branch (n : ℕ) (α : ℝ) : Set ℝ :=
  {z | ∃ (E : Exponents n) (x : Fields) (D : RadialData), E.α = α ∧ E.β = 0 ∧ E.γ = 0 ∧
    x ∈ fiber (physicalSystem E) ∧ RadialRows (physicalSystem E) (fields x) ∧
    Nonempty (RadialLaw D (physicalSystem E) (fields x)) ∧ E.P*E.Q*D.second ≤ 1 ∧
    z = E.P*E.Q*D.third}

theorem uniform_radial_gap_of_segments (ho : α < 2)
    (h : ∀ E : Exponents n, E.α = α → E.β = 0 → E.γ = 0 → Nonempty (Interior E)) :
    sSup (branch n α) < 1 := by
  rcases (branch n α).eq_empty_or_nonempty with e | ne
  · simp [e,Real.sSup_empty]
  obtain ⟨_,G,_,_,ga,_⟩ := id ne
  have hn := G.admissible.dim
  have hp : 0 < α := ga ▸ G.admissible.order
  have hl : α < n := ga ▸ G.admissible.subdim
  obtain ⟨C,b,pb,bound⟩ := Point.uniform_near_edges n α
  obtain ⟨d,pd,hd,mid⟩ := middle (C:=C) hn hl
  have pt : 0 < (n:ℝ)-α-d := by linarith
  let A := terminal n α d ((n:ℝ)-α-d) hn pd pt hp (by ring)
  let B := terminal n α ((n:ℝ)-α-d) d hn pt pd hp (by ring)
  have ea : A.a = d := terminal_a hn pd pt hp (by ring)
  have eb : B.a = (n:ℝ)-α-d := terminal_a hn pt pd hp (by ring)
  obtain ⟨I⟩ := h A rfl rfl rfl
  obtain ⟨J⟩ := h B rfl rfl rfl
  obtain ⟨L,pL,l⟩ := I.arc.bound
  obtain ⟨R,pR,r⟩ := J.arc.bound
  refine lt_of_le_of_lt (csSup_le ne ?_) (max_lt pb (max_lt pL pR))
  rintro _ ⟨E,x,D,a,u,v,hx,rows,⟨law⟩,e,rfl⟩
  have param := physical_params E u v (a.trans_lt ho)
  rcases le_or_gt C (max E.P E.Q) with k | k
  · have z : SphereParams n α (physicalSystem E) := by rw [←a]; exact param
    exact (bound ⟨_,_,D,z,rows,law,e⟩ k).trans (le_max_left _ _)
  have reg := (param.regular rows).1
  have second := (param.morse rows law e).1
  obtain ⟨a₁,a₂⟩ := mid E a u v k
  apply le_trans _ (le_max_right _ _)
  rcases le_total E.a (((n:ℝ)-α)/2) with i | i
  · refine (l _ (I.covers a u v ?_ hx reg law second)).trans (le_max_left _ _)
    rw [show A.α = α from rfl,ea,uIcc_comm,uIcc_of_le hd.le]
    exact ⟨a₁,i⟩
  · refine (r _ (J.covers a u v ?_ hx reg law second)).trans (le_max_right _ _)
    rw [show B.α = α from rfl,eb,uIcc_of_le (show ((n:ℝ)-α)/2 ≤ (n:ℝ)-α-d by linarith)]
    exact ⟨i,a₂⟩

end Segments

/-! ## From physical extremality to the second variation -/

namespace Euclidean
open Metric OddReflection

open Global (Exponents RadialData Space)
open TailsAndChart (Raw Regular RadialLaw firstMarginal score_inner score_ae score_action)
open scoped InnerProduct
variable {n : ℕ} {P Q p a b c d M B : ℝ} {u v : ℝ → ℝ} {μ : Measure ℝ}

theorem area (n : ℕ) [NeZero n] : 0 < MovingPlanes.surface n :=
  mul_pos (show 0 < (n : ℝ) by exact_mod_cast NeZero.pos n)
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

/-- Pull a full-measure radial property back to log radius. -/
theorem ae_log [NeZero n] {R : ℝ → Prop} (h : ∀ᵐ x : Space n, R ‖x‖) :
    ∀ᵐ t, R (exp t) := by
  classical
  let F := fun r => if R r then (0:ℝ) else 1
  have z : (fun x : Space n => F ‖x‖) =ᵐ[volume] (0 : Space n → ℝ) :=
    h.mono fun _ q => ite_eq_left q
  obtain ⟨i,e⟩ := MovingPlanes.polar_log F ((integrable_zero _ _ _).congr z.symm)
  rw [integral_congr_ae z] at e
  simp only [Pi.zero_apply,integral_zero] at e
  have nn (t : ℝ) : 0 ≤ MovingPlanes.R (MovingPlanes.surface n) n F t :=
    mul_nonneg (mul_pos (area n) (exp_pos _)).le (by unfold F; split <;> norm_num)
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn i).mp e.symm] with t ht
  by_contra k
  exact (mul_pos (area n) (exp_pos ((n:ℝ)*t))).ne' (by simpa [MovingPlanes.R,F,k] using ht)

def density (n : ℕ) (a P c : ℝ) (u : ℝ → ℝ) (r : ℝ) :=
  c * exp ((a-(n:ℝ))*log r) * u (log r) ^ P

def lift (n : ℕ) (a P c : ℝ) (u : ℝ → ℝ) (x : Space n) :=
  density n a P c u ‖x‖

/-- The two normalizing factors are allowed to differ. -/
def pair (E : Exponents n) (Z : Raw) (c d : ℝ) : Global.Pair n :=
  (lift n E.a E.P c Z.1,lift n E.b E.Q d Z.2)

theorem density_pos (h : ∀ t, 0 < u t) (pc : 0 < c) (r : ℝ) :
    0 < density n a P c u r := mul_pos (mul_pos pc (exp_pos _)) (rpow_pos_of_pos (h _) _)

structure Test (f : ℝ → ℝ) (B : ℝ) : Prop where
  m : Measurable f
  l : ∀ r, 0 ≤ f r
  b : ∀ r, f r ≤ B
  p : 0 ≤ B

theorem unit : Test (fun _ => 1) 1 :=
  ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,zero_le_one⟩

theorem clip (h : Riesz.L2 μ) (b : ∀ᵐ x ∂μ, h x ∈ Icc (0:ℝ) B) :
    ∃ f : ℝ → ℝ, Test f (max 0 B) ∧ h =ᵐ[μ] f := by
  refine ⟨fun t => max 0 (min B (h t)),⟨by fun_prop,fun _ => le_max_left _ _,
    fun _ => max_le_max le_rfl (min_le_left _ _),le_max_left _ _⟩,?_⟩
  filter_upwards [b] with t ht
  simp [min_eq_right ht.2,max_eq_right ht.1]

variable {f g : ℝ → ℝ}

theorem Test.mem {z : Space n → ℝ} (h : Test f B) (j : MemLp z (ENNReal.ofReal p) volume) :
    MemLp (fun x => z x * f ‖x‖) (ENNReal.ofReal p) volume := by
  refine (j.mul_const B).mono (j.1.mul (h.m.comp measurable_norm).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (h.l _),Real.norm_of_nonneg h.p]
  exact mul_le_mul_of_nonneg_left (h.b _) (norm_nonneg _)

theorem Test.marginal [IsProbabilityMeasure μ] (h : Test f B) (hu : Regular P u)
    (pm : 0 < M) (eq : μ = firstMarginal u P M) (hp : 0 < p) :
    M * (∫ r, f r ^ p ∂μ) = ∫ t, u t ^ (P+1) * f (exp t) ^ p := by
  have m : MemLp (fun t => f t ^ p) 2 μ := MemLp.of_bound
    (h.m.pow_const _).aestronglyMeasurable (B ^ p) (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (rpow_nonneg (h.l _) _)]
      exact rpow_le_rpow (h.l _) (h.b _) hp.le)
  have a := score_inner hu pm eq (m.toLp _) (Riesz.unitFn μ)
  rw [Riesz.unit_inner,integral_congr_ae m.coeFn_toLp] at a
  refine a.trans (integral_congr_ae ?_)
  filter_upwards [score_ae (R := fun r => m.toLp _ r = f r ^ p) hu pm eq m.coeFn_toLp,
    score_ae (R := fun r => Riesz.unitFn μ r = 1) hu pm eq Riesz.unit_ae] with t ht he
  rw [ht,he,mul_one]; rfl

theorem Test.physical [NeZero n] [IsProbabilityMeasure μ] (h : Test f B)
    (hu : Regular P u) (pm : 0 < M) (eq : μ = firstMarginal u P M) (pc : 0 < c)
    (hp : 0 < p) (ha : a*(P+1) = n) (ip : P*p = P+1)
    (m : MemLp (lift n a P c u) (ENNReal.ofReal p) volume) :
    (∫ x : Space n, |lift n a P c u x * f ‖x‖| ^ p) =
      MovingPlanes.surface n * c^p * (M * ∫ r, f r ^ p ∂μ) := by
  have i := (h.mem m).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] at i
  have t := (MovingPlanes.polar_log (fun r => |density n a P c u r * f r|^p) i).2
  refine t.trans ?_
  rw [h.marginal hu pm eq hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [MovingPlanes.R,abs_of_nonneg (mul_nonneg (density_pos hu.pos pc _).le (h.l _)),
    Real.mul_rpow (density_pos hu.pos pc _).le (h.l _),density,log_exp,
    Real.mul_rpow (by positivity) (rpow_pos_of_pos (hu.pos t) _).le,
    Real.mul_rpow pc.le (exp_pos _).le,←Real.rpow_mul (hu.pos t).le,ip,← exp_mul]
  have e : ((a-(n:ℝ))*t)*p = -((n:ℝ)*t) := by
    have g : (a-(n:ℝ))*p = -(n:ℝ) := by linear_combination (p-1)*ha - a*ip
    linear_combination t*g
  rw [e,exp_neg]
  field_simp

theorem Test.norm [NeZero n] [IsProbabilityMeasure μ] (h : Test f B)
    (hu : Regular P u) (pm : 0 < M) (eq : μ = firstMarginal u P M) (pc : 0 < c)
    (hp : 0 < p) (ha : a*(P+1) = n) (ip : P*p = P+1)
    (m : MemLp (lift n a P c u) (ENNReal.ofReal p) volume)
    (w : (∫ x, |lift n a P c u x| ^ p) = 1) :
    (eLpNorm (fun x => lift n a P c u x * f ‖x‖) (ENNReal.ofReal p) volume).toReal =
      (∫ r, f r ^ p ∂μ) ^ (1/p) := by
  have i := unit.physical hu pm eq pc hp ha ip m
  simp only [mul_one,Real.one_rpow,integral_const,probReal_univ,smul_eq_mul,w] at i
  rw [(h.mem m).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs,h.physical hu pm eq pc hp ha ip m,←mul_assoc,←i,one_mul,one_div]
  exact ENNReal.toReal_ofReal (rpow_nonneg (integral_nonneg fun r =>
    rpow_nonneg (h.l r) _) _)

variable (E : Exponents n) (hb : E.β = 0) (hg : E.γ = 0)
open SecantSpectrum (standardPole standardPole_unit)

def potential (E : Exponents n) (g : ℝ → ℝ) (r : ℝ) :=
  Rearrangement.radialRiesz (standardPole n) ((n:ℝ)-E.α) g r

include hb hg in
theorem radial (g : ℝ → ℝ) (x : Space n) :
    E.potential E.β E.γ (fun y => g ‖y‖) x = potential E g ‖x‖ := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  simp only [Global.Exponents.potential,hb,hg,neg_zero,Real.rpow_zero,mul_one,one_mul]
  exact Rearrangement.riesz_radial (standardPole_unit hn) _ _ _

include hb hg in
theorem potential_int (hv : Regular E.Q v) (pd : 0 < d)
    (m : MemLp (lift n E.b E.Q d v) (ENNReal.ofReal E.r) volume) :
    ∀ᵐ t, Integrable (fun y : Space n =>
      riesz ((n:ℝ)-E.α) (exp t • standardPole n) y * lift n E.b E.Q d v y) := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have p (x : Space n) : 0 < lift n E.b E.Q d v x := density_pos hv.pos pd _
  have s : Function.support (lift n E.b E.Q d v) = univ :=
    Set.eq_univ_of_forall fun x => (p x).ne'
  have l := E.potential_pos m (ae_of_all _ fun x => (p x).le) (by rw [s]; exact isOpen_univ.measure_pos volume univ_nonempty)
  have h : ∀ᵐ x : Space n, 0 < potential E (density n E.b E.Q d v) ‖x‖ := by
    filter_upwards [l] with x hx
    rw [← radial E hb hg]
    exact hx
  filter_upwards [ae_log (R := fun r => 0 < potential E (density n E.b E.Q d v) r) h] with t ht
  exact Integrable.of_integral_ne_zero ht.ne'

include hb hg in
theorem weighted_row (hv : Regular E.Q v) (pd : 0 < d)
    (m : MemLp (lift n E.b E.Q d v) (ENNReal.ofReal E.r) volume)
    (k : Test g B) :
    ∀ᵐ t, exp (E.a*t) * potential E (fun r => density n E.b E.Q d v r * g r) (exp t) =
      d * TailsAndChart.conv (physicalSystem E).G (fun y => v y ^ E.Q * g (exp y)) t := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let F := fun r => density n E.b E.Q d v r * g r
  let w := fun y => v y ^ E.Q * g (exp y)
  have hF (s : ℝ) : F (exp s) = exp ((E.b-(n:ℝ))*s) * (d * w s) := by
    simp only [F,density,log_exp,w]; ring
  have p : (n:ℝ)-E.α-E.b = E.a := by
    have a : (E.a-E.β)+(E.b-E.γ) = (n:ℝ)-E.α := (Riesz.steinWeiss E.admissible).sumAB
    linarith
  filter_upwards [potential_int E hb hg hv pd m] with t ht
  have j : Integrable (fun y : Space n =>
      riesz ((n:ℝ)-E.α) (exp t • standardPole n) y * F ‖y‖) := by
    simp only [F,←mul_assoc]
    exact ht.mul_bdd (k.m.comp measurable_norm).aestronglyMeasurable
      (c:=B) (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (k.l _)]; exact k.b _)
  have e := MovingPlanes.B_eq_lag (l:=(n:ℝ)-E.α) (standardPole_unit hn) hF t j
  rw [MovingPlanes.B,←mul_assoc,←exp_add,show -E.b*t + ((n:ℝ)-E.α)*t = E.a*t by
    linear_combination t*p,p] at e
  refine e.trans ?_
  rw [MovingPlanes.lag,TailsAndChart.conv,
    ←integral_sub_left_eq_self (fun z => (physicalSystem E).G z * w (t-z)) volume t,
    ←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [physicalSystem,hb,hg,sub_zero,sub_sub_cancel,w]
  ring

include hb hg in
theorem pairing (hu : Regular E.P u) (hv : Regular E.Q v) (pd : 0 < d)
    (m : MemLp (lift n E.a E.P c u) (ENNReal.ofReal E.p) volume)
    (j : MemLp (lift n E.b E.Q d v) (ENNReal.ofReal E.r) volume)
    {D : RadialData} (L : RadialLaw D (physicalSystem E) (u,v))
    (F : Test f B) {C : ℝ} (G : Test g C) {h : Riesz.L2 D.μ} {k : Riesz.L2 D.ν}
    (i : h =ᵐ[D.μ] f) (o : k =ᵐ[D.ν] g) :
    E.pairing (fun x => lift n E.a E.P c u x * f ‖x‖,fun y => lift n E.b E.Q d v y * g ‖y‖) =
      MovingPlanes.surface n * c * d * L.M * ⟪h,D.C k⟫ := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let U := fun r => density n E.a E.P c u r * f r
  let V := fun r => density n E.b E.Q d v r * g r
  have a := score_ae (R := fun x => h x = f x) hu L.pos L.left i
  have b := score_ae (R := fun y => k y = g y) hv L.pos L.right o
  have act := score_action (G:=(physicalSystem E).G) hu hv L.pos L.left L.right D.reprC
    L.kernel (b:=k) (g:=fun y => g (exp y)) b
  have r : E.potential E.β E.γ (fun y => lift n E.b E.Q d v y * g ‖y‖) =
      fun x => potential E V ‖x‖ := funext (radial E hb hg V)
  have t := E.pairing_integrable (F.mem m) (G.mem j)
  rw [r] at t
  rw [Global.Exponents.pairing,r]
  change (∫ x : Space n, U ‖x‖ * potential E V ‖x‖) = _
  rw [(MovingPlanes.polar_log (fun r => U r * potential E V r) t).2,
    mul_assoc _ L.M,score_inner hu L.pos L.left,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [a,act,weighted_row E hb hg hv pd j G] with t ht he hq
  change exp (E.a*t) * potential E V (exp t) = _ at hq
  rw [←he] at hq
  simp only [MovingPlanes.R,U,density,log_exp,TailsAndChart.power,ht,Real.rpow_add_one (hu.pos t).ne']
  rw [show (E.a-(n:ℝ))*t = E.a*t-(n:ℝ)*t by ring,exp_sub]
  field_simp
  linear_combination (norm := ring_nf) (MovingPlanes.surface n * c * u t ^ E.P * f (exp t)) * hq

private theorem index_p {p : ℝ} (hp : 1 < p) : 1/(p-1)*p = 1/(p-1)+1 := by
  have a : 0 < p-1 := sub_pos.mpr hp
  field_simp
  ring

include hb hg in
theorem maximal (hu : Regular E.P u) (hv : Regular E.Q v) (pc : 0 < c) (pd : 0 < d)
    {D : RadialData} (L : RadialLaw D (physicalSystem E) (u,v))
    (ext : E.extremal (pair E (u,v) c d)) : Maximal D E.p E.r := by
  have hn : 1 ≤ n := by exact_mod_cast E.admissible.dim
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let _ := D.probμ
  let _ := D.probν
  have id := Riesz.steinWeiss E.admissible
  have pp : 0 < E.P+1 := add_pos id.P_pos zero_lt_one
  have pq : 0 < E.Q+1 := add_pos id.Q_pos zero_lt_one
  have a : E.a*(E.P+1) = n := div_mul_cancel₀ _ pp.ne'
  have b : E.b*(E.Q+1) = n := div_mul_cancel₀ _ pq.ne'
  have m : MemLp (lift n E.a E.P c u) (ENNReal.ofReal E.p) volume := ext.1.1
  have j : MemLp (lift n E.b E.Q d v) (ENNReal.ofReal E.r) volume := ext.1.2.1
  let W := MovingPlanes.surface n * c * d * L.M
  have pw : 0 < W := mul_pos (mul_pos (mul_pos (area n) pc) pd) L.pos
  have w : E.pairing (pair E (u,v) c d) = W := by
    have e := pairing E hb hg hu hv pd m j L unit unit (h:=Riesz.unitFn D.μ)
      (k:=Riesz.unitFn D.ν) Riesz.unit_ae Riesz.unit_ae
    rw [Riesz.row_unit D.law D.reprC,Riesz.unit_inner,
      integral_congr_ae (Riesz.unit_ae (μ:=D.μ)),integral_const,probReal_univ,smul_eq_mul] at e
    simp only [mul_one] at e
    exact e
  have sharp : E.sharp = ‖E.pairing (pair E (u,v) c d)‖ₑ := by
    refine le_antisymm (iSup₂_le fun y hy => ?_) (E.unit_le_sharp ext.1)
    rw [Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (ext.2.2 y hy)
  intro h k B hi kj
  obtain ⟨f,F,i⟩ := clip _ hi
  obtain ⟨g,G,o⟩ := clip _ kj
  have e := pairing E hb hg hu hv pd m j L F G i o
  have r := E.pairing_le (F.mem m) (G.mem j)
  rw [sharp,w,e,Real.enorm_eq_ofReal_abs,Real.enorm_eq_ofReal_abs,abs_of_pos pw] at r
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.mem m).2.ne) (G.mem j).2.ne) r
  rw [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pw.le,F.norm hu L.pos L.left pc (zero_lt_one.trans id.p_gt) a
      (index_p id.p_gt) m ext.1.2.2.1,G.norm hv L.pos L.right pd (zero_lt_one.trans id.r_gt) b
      (index_p id.r_gt) j ext.1.2.2.2,mul_assoc W] at l
  have fi : (fun x => h x ^ E.p) =ᵐ[D.μ] (fun x => f x ^ E.p) :=
    i.mono fun _ z => congrArg (· ^ E.p) z
  have go : (fun y => k y ^ E.r) =ᵐ[D.ν] (fun y => g y ^ E.r) :=
    o.mono fun _ z => congrArg (· ^ E.r) z
  rw [integral_congr_ae fi,integral_congr_ae go]
  exact le_of_mul_le_mul_left ((le_abs_self _).trans l) pw

end Euclidean

section Extremizers
open TailsAndChart (Fields fields fiber RadialLaw)
open Global (Exponents RadialData)
variable {n : ℕ} {α : ℝ} {E : Exponents n} {x : Fields} {D : RadialData}

theorem Euclidean.variation (hb : E.β = 0) (hg : E.γ = 0) (ho : E.α < 2)
    (r : RadialRows (physicalSystem E) (fields x))
    (L : RadialLaw D (physicalSystem E) (fields x))
    {c d : ℝ} (pc : 0 < c) (pd : 0 < d) (ext : E.extremal (Euclidean.pair E (fields x) c d)) :
    E.P * E.Q * D.second ≤ 1 := by
  obtain ⟨hu,hv,_⟩ := (physical_params E hb hg ho).regular r
  exact variation_of_maximal (Riesz.steinWeiss E.admissible).p_gt
    (Riesz.steinWeiss E.admissible).r_gt
    (Euclidean.maximal E hb hg hu hv pc pd L ext)

/-- Physical data at a median-normalized extremizer. The law specifies
the operator whose spectral values are measured. -/
structure Extremizer (n : ℕ) (α : ℝ) where
  E : Exponents n
  order : E.α = α
  left : E.β = 0
  right : E.γ = 0
  x : Fields
  sol : x ∈ fiber (physicalSystem E)
  dec : StrictAntiOn (SecantSpectrum.unroll (E.a-E.β) x.1) (Ioi 0) ∧
    StrictAntiOn (SecantSpectrum.unroll (E.b-E.γ) x.2) (Ioi 0)
  D : RadialData
  law : RadialLaw D (physicalSystem E) (fields x)
  opt : ∃ c > 0, ∃ d > 0, E.extremal (Euclidean.pair E (fields x) c d)

namespace Extremizer
variable (y : Extremizer n α) (ho : α < 2)

def point (ho : α < 2) : Point n α where
  p := physicalSystem y.E
  Z := fields y.x
  D := y.D
  params := (congrArg (fun r => SphereParams n r (physicalSystem y.E)) y.order).mp
    (physical_params _ y.left y.right (y.order.trans_lt ho))
  rows := rows_of_fiber y.sol y.dec
  law := y.law
  variation := by
    obtain ⟨_,pc,_,pd,h⟩ := y.opt
    exact Euclidean.variation y.left y.right (y.order.trans_lt ho) (rows_of_fiber y.sol y.dec)
      y.law pc pd h

def value := y.E.P*y.E.Q*y.D.third

include ho in
theorem mem : y.value ∈ branch n α :=
  ⟨y.E,y.x,y.D,y.order,y.left,y.right,y.sol,(y.point ho).rows,⟨y.law⟩,(y.point ho).variation,rfl⟩

private theorem divergent {p : ℕ → ℝ} (h : ∀ i, 1 < p i) (l : Tendsto p atTop (𝓝 1)) :
    Tendsto (fun i => 1 / (p i-1)) atTop atTop := by
  have a : Tendsto (fun i => p i-1) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using l.sub_const 1,Eventually.of_forall fun i => sub_pos.mpr (h i)⟩
  simpa only [one_div] using! tendsto_inv_nhdsGT_zero.comp a

include ho in
theorem edge_of_extremizers (z : ℕ → Extremizer n α)
    (l : Tendsto (fun i => (z i).E.p) atTop (𝓝 1) ∨
      Tendsto (fun i => (z i).E.r) atTop (𝓝 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (fun j => (z (φ j)).value)) := by
  rcases l with h | h
  · exact Point.edgeP (fun i => (z i).point ho)
      (divergent (fun i => (Riesz.steinWeiss (z i).E.admissible).p_gt) h)
  · exact Point.edgeQ (fun i => (z i).point ho)
      (divergent (fun i => (Riesz.steinWeiss (z i).E.admissible).r_gt) h)

include ho in
theorem uniform_of_segments
    (h : ∀ E : Exponents n, E.α = α → E.β = 0 → E.γ = 0 → Nonempty (Interior E)) :
    sSup (Set.range (value (n:=n) (α:=α))) < 1 := by
  rcases (Set.range (value (n:=n) (α:=α))).eq_empty_or_nonempty with i | i
  · simp [i,Real.sSup_empty]
  exact lt_of_le_of_lt (csSup_le i (by
    rintro _ ⟨z,rfl⟩
    exact le_csSup (show BddAbove (branch n α) from by
      refine ⟨1,?_⟩
      rintro _ ⟨F,w,T,a,u,v,_,r,⟨L⟩,e,rfl⟩
      exact ((physical_params F u v (a.trans_lt ho)).morse r L e).2.le) (z.mem ho)))
    (uniform_radial_gap_of_segments ho h)

end Extremizer
end Extremizers

/-! ## Regularity of the limiting logarithmic equation -/

namespace EdgeRegularity
variable {g k F : ℝ → ℝ} {N M q c n : ℝ}

/-- The residual increases up to zero on the negative axis, and decreases
from zero on the positive one. Its value at zero is immaterial. -/
structure TwoSides (g : ℝ → ℝ) : Prop where
  i : Integrable g
  m : Measurable g
  p : ∀ t, 0 ≤ g t
  l : MonotoneOn g (Iio 0)
  r : AntitoneOn g (Ioi 0)

theorem residual_sides {d : ℕ} {α l : ℝ} (ha : 0 < α) (ho : α < min 2 (d:ℝ))
    (hl : 0 < l) : TwoSides (residual (seriesLag d α l 0)) := by
  obtain ⟨i,m⟩ := series_error ha ho hl
  let F := fun t => Riesz.omegaSer d α (exp (-|t|)) 1
  have f (t : ℝ) (ht : t ≠ 0) : exp (-|t|) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr ht))⟩
  have e (t : ℝ) (ht : t ≠ 0) :
      seriesLag d α l 0 t = exp (-l * max t 0) * F t := by simp [seriesLag,cylG0,ht,F]
  refine ⟨i,m,?_,?_,?_⟩
  · intro t
    by_cases h : t = 0
    · simp [h,LeftEdge.residual,seriesLag,cylG0]
    have a := (kernel_bounds (l:=l) ha ho h).1
    rw [LeftEdge.residual,sub_nonneg]
    split
    next k => simpa [max_eq_right k.le] using a
    next => exact (exp_pos _).le.trans a
  · intro x hx y hy w
    change x < 0 at hx
    change y < 0 at hy
    simp only [LeftEdge.residual,e x hx.ne,e y hy.ne,max_eq_right hx.le,max_eq_right hy.le,
      ite_eq_left hx,ite_eq_left hy,mul_zero,exp_zero,one_mul]
    exact (sub_le_sub_iff_right (1:ℝ)).mpr (Riesz.omega_mono ha ho.le 1
      (f x hx.ne) (f y hy.ne) (by simpa [abs_of_neg hx,abs_of_neg hy] using w))
  · intro x hx y hy w
    change 0 < x at hx
    change 0 < y at hy
    simp only [LeftEdge.residual,e x hx.ne',e y hy.ne',max_eq_left hx.le,max_eq_left hy.le,
      ite_eq_right hx.not_gt,ite_eq_right hy.not_gt,sub_zero]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left w (by linarith)))
      (Riesz.omega_mono ha ho.le 1 (f y hy.ne') (f x hx.ne')
        (by simpa [abs_of_pos hx,abs_of_pos hy] using w))
      (Riesz.omega_pos ha ho.le (f _ hy.ne')).le (exp_pos _).le

theorem TwoSides.translate (H : TwoSides g) (b : ∀ t, g t ≤ N) {h : ℝ} (ph : 0 ≤ h) :
    (∫ z, |g (z+h) - g z|) ≤ 2*N*h := by
  let w := (Iio (0:ℝ)).indicator g
  let u := (Ico (-h) (0:ℝ)).indicator (fun _ => N)
  have i : Integrable w := H.i.indicator measurableSet_Iio
  have j : Integrable u := (integrableOn_const (s:=Ico (-h) (0:ℝ)) (hs:=by simp [Real.volume_Ico])).integrable_indicator
    measurableSet_Ico
  have a : Integrable (fun z => w (z+h)-w z) := (i.comp_add_right h).sub i
  have au : Integrable (fun z => w (z+h)-w z+u z) := a.add j
  have k : Integrable (fun z => g (z+h)-g z) := (H.i.comp_add_right h).sub H.i
  have bound (z : ℝ) (nz : z ≠ 0) : |g (z+h) - g z| ≤
      2 * (w (z+h)-w z + u z) - (g (z+h) - g z) := by
    have p : 0 ≤ N := (H.p 0).trans (b 0)
    apply abs_le.mpr
    rcases lt_or_gt_of_ne nz with l | l
    · by_cases t : z+h < 0
      · have r := H.l (show z ∈ Iio (0:ℝ) from l) t (by linarith)
        simp only [w,u,indicator_apply,mem_Iio,mem_Ico,ite_eq_left l,ite_eq_left t,
          ite_eq_right (show ¬(-h ≤ z ∧ z < 0) by grind)]
        constructor <;> linarith
      · simp only [w,u,indicator_apply,mem_Iio,mem_Ico,ite_eq_left l,ite_eq_right t,
          ite_eq_left (show -h ≤ z ∧ z < 0 by grind)]
        constructor <;> linarith [b z,b (z+h)]
    · have t : 0 < z+h := by linarith
      have r := H.r (show z ∈ Ioi (0:ℝ) from l) t (by linarith)
      simp only [w,u,indicator_apply,mem_Iio,mem_Ico,ite_eq_right l.not_gt,ite_eq_right t.not_gt,
        ite_eq_right (show ¬(-h ≤ z ∧ z < 0) by grind)]
      constructor <;> linarith
  refine (integral_mono_ae k.abs ((au.const_mul 2).sub k)
    ((volume.ae_ne 0).mono bound)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (au.const_mul 2) k,integral_const_mul,integral_add a j,
    integral_sub (i.comp_add_right h) i,integral_sub (H.i.comp_add_right h) H.i,
    integral_add_right_eq_self,integral_add_right_eq_self]
  rw [show (∫ z, u z) = h*N by
    unfold u
    rw [integral_indicator measurableSet_Ico,setIntegral_const,
      Real.volume_real_Ico_of_le (by linarith : -h ≤ (0:ℝ)),smul_eq_mul];ring]
  ring

theorem TwoSides.cut (H : TwoSides g) {ε : ℝ} (e : 0 < ε) :
    ∃ N > 0, ∃ w : ℝ → ℝ, TwoSides w ∧ (∀ t, w t ≤ N) ∧
      ∫ z, ‖g z - w z‖ ≤ ε := by
  obtain ⟨_,_,N,p,v,i,b,r⟩ := choose_height (τ:=2*ε) (C:=1) (by positivity)
    zero_le_one H.m H.i H.p
  let w := fun t => min (g t) N
  have a : Integrable w := H.i.mono' (H.m.min measurable_const).aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (le_min (H.p t) p.le)];exact min_le_left _ _)
  refine ⟨N,p,w,⟨a,H.m.min measurable_const,fun t => le_min (H.p t) p.le,
    fun _ hx _ hy h => min_le_min (H.l hx hy h) le_rfl,
    fun _ hx _ hy h => min_le_min (H.r hx hy h) le_rfl⟩,fun _ => min_le_right _ _,?_⟩
  refine (integral_mono (show Integrable (fun z => ‖g z-w z‖) from (H.i.sub a).norm)
    i.norm ?_).trans (show (∫ z, ‖v z‖) ≤ ε by linarith)
  intro t
  dsimp only [w]
  rcases le_or_gt (g t) N with t' | t'
  · simp [min_eq_left t']
  rw [min_eq_right t'.le,Real.norm_of_nonneg (sub_pos.mpr t').le]
  linarith [(r t).2 t']

private theorem cost (i : Integrable g) (f : Continuous F) (b : ∀ t, ‖F t‖ ≤ M) (x : ℝ) :
    Integrable (fun z => g z * F (x-z)) :=
  i.mul_bdd (c:=M) (by fun_prop) (ae_of_all _ fun _ => b _)

theorem TwoSides.smooth (H : TwoSides g) (b : ∀ t, g t ≤ N)
    (f : Continuous F) (a : ∀ t, ‖F t‖ ≤ M) (x y : ℝ) :
    ‖conv g F x - conv g F y‖ ≤ M*(2*N)*dist x y := by
  wlog e : y ≤ x generalizing x y
  · rw [norm_sub_rev,dist_comm]
    exact this y x (le_of_not_ge e)
  let h := x-y
  have i := H.i.comp_add_right h
  have j : Integrable (fun z => g (z+h)-g z) := i.sub H.i
  rw [conv,conv,←integral_add_right_eq_self (fun z => g z * F (x-z)) h]
  simp only [show ∀ z, x-(z+h) = y-z from fun _ => by unfold h; ring]
  rw [← integral_sub (cost i f a y) (cost H.i f a y)]
  simp_rw [← sub_mul]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (cost j f a y).norm (j.norm.mul_const M) ?_).trans ?_)
  · filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (a _) (norm_nonneg _)
  rw [integral_mul_const,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr e)]
  refine (mul_le_mul_of_nonneg_right (H.translate b (sub_nonneg.mpr e))
    ((norm_nonneg _).trans (a 0))).trans_eq ?_
  ring

theorem TwoSides.modulus (H : TwoSides g) (f : Continuous F)
    (a : ∀ t, ‖F t‖ ≤ M) {ε : ℝ} (e : 0 < ε) :
    ∃ L ≥ 0, ∀ x y R, 0 ≤ R → (∀ z, ‖F (x-z)-F (y-z)‖ ≤ R) →
      ‖conv g F x - conv g F y‖ ≤ L*dist x y + ε*R := by
  obtain ⟨N,p,w,h,b,q⟩ := H.cut e
  have m := (norm_nonneg _).trans (a 0)
  refine ⟨M*(2*N),by positivity,?_⟩
  intro x y R r u
  let U := fun z => g z - w z
  have i : Integrable U := H.i.sub h.i
  have eq (x : ℝ) : conv g F x = conv w F x + conv U F x := by
    rw [conv,conv,conv,←integral_add (cost h.i f a x) (cost i f a x)]
    simp only [← add_mul,U,add_sub_cancel]
  rw [eq x,eq y,add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add (h.smooth b f a x y) ?_)
  rw [conv,conv,←integral_sub (cost i f a x) (cost i f a y)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (show Integrable (fun z => ‖U z * F (x-z) - U z * F (y-z)‖) from
      ((cost i f a x).sub (cost i f a y)).norm) (i.norm.mul_const R) ?_).trans ?_)
  · filter_upwards with z
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (u _) (norm_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right q r

theorem primitive (f : Continuous F) (a : ∀ t, ‖F t‖ ≤ M)
    (i : ∀ t, IntegrableOn F (Iio t)) :
    ContDiff ℝ 1 (prim F) ∧ ∀ x y, ‖prim F x - prim F y‖ ≤ M * dist x y := by
  have p := (norm_nonneg _).trans (a 0)
  have h (x : ℝ) : HasDerivAt (prim F) (F x) x :=
    Shells.prefix_deriv f.measurable i x f.continuousAt
  have d : Differentiable ℝ (prim F) := fun x => (h x).differentiableAt
  have r : deriv (prim F) = F := funext fun x => (h x).deriv
  have l : LipschitzWith ⟨M,p⟩ (prim F) :=
    lipschitzWith_of_nnnorm_deriv_le d fun z => NNReal.coe_le_coe.mp
      (by rw [r]; exact a z)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨d,by rw [r];exact f⟩,fun x y => ?_⟩
  rw [←dist_eq_norm]
  exact l.dist_le_mul _ _

theorem smooth_conv (i : Integrable g) (f : Continuous F) (a : ∀ t, ‖F t‖ ≤ M)
    {L : ℝ≥0} (l : LipschitzWith L F) : ContDiff ℝ 1 (conv g F) := by
  have e : conv g F = MovingPlanes.lag g F := by
    ext t
    rw [conv,MovingPlanes.lag,←integral_sub_left_eq_self (fun z => g z * F (t-z)) volume t]
    simp only [sub_sub_cancel]
  rw [e]
  exact (MovingPlanes.lag_C1 i (memLp_top_of_bound f.aestronglyMeasurable M
    (ae_of_all _ a)) l).1

variable {ρ B Φ : ℝ → ℝ} {ω : ℝ}

/-- A comparison of the logarithms transfers to the entire positive
row, even when the power lies below one. -/
theorem transfer (pn : 0 < n) (pq : 0 < q) (pw : 0 < ω) (m : ∀ t, 0 ≤ k t)
    (eq : ∀ t, ρ t = exp (n*t) * (ω * exp (Φ t)))
    (r : B = revConv k ρ) (pb : ∀ t, 0 < B t) (b : ∀ t, ‖B t ^ q‖ ≤ M)
    {δ D : ℝ} (pd : 0 ≤ δ) (p : 0 ≤ D) (l : ∀ x y, dist x y ≤ δ → ‖Φ x - Φ y‖ ≤ D)
    {x y : ℝ} (d : dist x y ≤ δ) :
    B x ^ q - B y ^ q ≤ (n*δ+D)*q*M := by
  let A := n*δ+D
  have h (z : ℝ) : exp (-A) * ρ (x+z) ≤ ρ (y+z) := by
    rw [eq,eq,mul_left_comm _ ω (exp (Φ (x+z))),mul_left_comm _ ω (exp (Φ (y+z))),
      mul_left_comm _ ω,←exp_add,←exp_add,←exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) pw.le
    have w := l (x+z) (y+z) (by simpa using d)
    rw [Real.norm_eq_abs] at w
    rw [Real.dist_eq] at d
    unfold A
    linarith [(abs_le.mp w).2,mul_le_mul_of_nonneg_left (abs_le.mp d).2 pn.le]
  have i (t) : Integrable (fun z => k z * ρ (t+z)) :=
    Integrable.of_integral_ne_zero (show revConv k ρ t ≠ 0 by rw [←r];exact (pb _).ne')
  have a : exp (-A)*B x ≤ B y := by
    rw [r,revConv,revConv,←integral_const_mul]
    refine integral_mono ((i x).const_mul _) (i y) ?_
    intro z
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h z) (m z)
  have e := Real.rpow_le_rpow (mul_pos (exp_pos _) (pb _)).le a pq.le
  rw [Real.mul_rpow (exp_pos _).le (pb _).le,←exp_mul] at e
  have pa : 0 ≤ A := add_nonneg (mul_nonneg pn.le pd) p
  have j : B x ^ q ≤ M := (le_abs_self _).trans (b x)
  have v := mul_le_mul_of_nonneg_right (add_one_le_exp (-A*q))
    (rpow_pos_of_pos (pb x) q).le
  change _ ≤ A*q*M
  linarith [mul_le_mul_of_nonneg_left j (mul_nonneg pa pq.le)]

theorem regular (pn : 0 < n) (pq : 0 < q) (pw : 0 < ω) (pc : 0 < c)
    (m : ∀ t, 0 ≤ k t) (hg : TwoSides g) (pm : 0 < M)
    (eq : ∀ t, ρ t = exp (n*t) * (ω * exp (Φ t)))
    (r : B = revConv k ρ) (pb : ∀ t, 0 < B t) (b : ∀ t, ‖B t ^ q‖ ≤ M)
    (f : Continuous (fun t => B t ^ q))
    (i : ∀ t, IntegrableOn (fun x => B x ^ q) (Iio t))
    (l : ∀ t, Φ t = c * (-prim (fun x => B x ^ q) t + conv g (fun x => B x ^ q) t)) :
    ContDiff ℝ 1 Φ := by
  let F := fun x => B x ^ q
  let ε := 1 / (2*c*q*M)
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨L,pL,mod⟩ := hg.modulus f b pe
  obtain ⟨j,u⟩ := primitive f b i
  let A := (n + c*(M+L))*q*M
  have pa : 0 < A := by unfold A; positivity
  have lip : LipschitzWith ⟨2*A,by positivity⟩ F := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    let δ := dist x y
    have pd : 0 ≤ δ := dist_nonneg
    let V : Set ℝ := {v | ∃ t s, dist t s ≤ δ ∧ v = ‖F t - F s‖}
    let R := sSup V
    have bd : BddAbove V := by
      refine ⟨M+M,?_⟩
      rintro _ ⟨t,s,_,rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (b t) (b s))
    have inV (t s) (d : dist t s ≤ δ) : ‖F t - F s‖ ∈ V := ⟨t,s,d,rfl⟩
    have mem := inV x y le_rfl
    have pr : 0 ≤ R := (norm_nonneg _).trans (le_csSup bd mem)
    let D := c*((M+L)*δ + ε*R)
    have pD : 0 ≤ D := by unfold D; positivity
    have l' (t s) (d : dist t s ≤ δ) : ‖Φ t - Φ s‖ ≤ D := by
      rw [l,l,←mul_sub,norm_mul,Real.norm_of_nonneg pc.le,add_sub_add_comm]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) pc.le
      have h := mod t s R pr (fun z => le_csSup bd (inV (t-z) (s-z) (by simpa using d)))
      rw [neg_sub_neg,norm_sub_rev]
      linarith [u t s,mul_le_mul_of_nonneg_left d (add_nonneg pm.le pL)]
    have H {t s : ℝ} (a : dist t s ≤ δ) := transfer pn pq pw m eq r pb b pd pD l' a
    have w : R ≤ (n*δ+D)*q*M := by
      refine csSup_le ⟨_,mem⟩ ?_
      rintro _ ⟨t,s,d,rfl⟩
      rw [Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨H d,H (by rwa [dist_comm])⟩
    have e : (n*δ+D)*q*M = A*δ + R/2 := by
      unfold D A ε
      field_simp
      ring
    rw [dist_eq_norm]
    change _ ≤ 2*A*δ
    exact (le_csSup bd mem).trans (show R ≤ 2*A*δ by linarith)
  rw [show Φ = (fun t => c * (-prim F t + conv g F t)) from funext l]
  exact contDiff_const.mul (j.neg.add (smooth_conv hg.i f b lip))

end EdgeRegularity

namespace Shells.Selection
variable {n : ℕ} {α q ω C δ : ℝ} {d : Shells n α q ω}
    (s : d.Selection C δ)

theorem smooth : ContDiff ℝ 1 s.f := by
  obtain ⟨M,p,b⟩ := s.tail.scaled s.pc s.pd
  have h (t) : ‖s.B t ^ q‖ ≤ M * exp (α * min t 0) :=
    le_of_tendsto (s.limS t).norm (Eventually.of_forall fun j =>
      (b _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (sub_le_self _ (mul_nonneg (d.pe _).le (le_max_right _ _)))) p.le))
  have a (t) : ‖s.B t ^ q‖ ≤ M := (h t).trans (mul_le_of_le_one_right p.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.hp.le (min_le_right _ _))))
  have f := (Real.continuous_rpow_const d.hq.le).comp s.contB
  have i (t) := (prim_cost d.hp p.le f.measurable h t).1
  have e (t) : s.ρ t = exp ((n:ℝ)*t) * (ω * exp (s.Φ t)) := by
    rw [ρ,W,(s.identify t).2]
  have r : ContDiff ℝ 1 s.Φ := EdgeRegularity.regular d.pn d.hq d.hω
    (mul_pos d.pn (add_pos d.hq zero_lt_one)) (lag_nonneg d.hp d.ho _ _)
    (EdgeRegularity.residual_sides d.hp d.ho d.pl) p e
    (show s.B = _ from rfl) s.posB a f i (fun _ => rfl)
  rw [show s.f = (fun t => exp (s.Φ t)) from funext fun t => (s.identify t).2]
  exact Real.contDiff_exp.comp r

/-- Track 09's differential identity and mass balance for the actual
subsequence. No differentiability of the Helly limit is assumed. -/
theorem balance :
    let g := LeftEdge.residual (seriesLag n α ((n:ℝ)-α) 0)
    (∀ᵐ t, HasDerivAt s.B (s.ρ t + revConv g (deriv s.ρ) t) t) ∧
      (∫ t, s.ρ t) = 1 := s.derivative s.smooth

end Shells.Selection

/-! ## The entire open unweighted branch -/

section WholeBranch

open Global (Exponents Segment RadialData)
open TailsAndChart (Fields fields fiber)
open SegmentProof

variable {n : ℕ} {α : ℝ}

theorem decreasing (E : Exponents n) (hb : E.β = 0) (hg : E.γ = 0) :
    FiberDecreasing E :=
  fiberDecreasing_of_unweightedCentering E hb hg (fun hz =>
    CenterProof.unweighted_centering E hb hg hz)

set_option maxHeartbeats 1400000 in
/-- The center-to-target path, including the full closed Morse graph.
The value assigned off the solution graph is irrelevant. -/
def interior (E : Exponents n) (hb : E.β = 0) (hg : E.γ = 0) (ho : E.α < 2)
    (fallback : RadialData) : Interior E := by
  classical
  have z := pathExponents_unweighted E hb hg
  have dec (s : Segment) := decreasing (pathExponents E s) (z s).1 (z s).2
  let D (s : Segment) (x : Fields) :=
    if hx : x ∈ fiber (cylOfExponents (pathExponents E s)) then
      radialOfFiber (pathExponents E s) ho.le hx (dec s x hx)
    else fallback
  have eq (s : Segment) (x : Fields) (h : x ∈ fiber (pathCylinder E s.1)) :
      D s x = radialOfFiber (pathExponents E s) ho.le
        (by rwa [cylOfExponents_pathExponents E s])
        (dec s x (by rwa [cylOfExponents_pathExponents E s])) := by
    unfold D
    rw [dite_eq_left (show x ∈ fiber (cylOfExponents (pathExponents E s)) by
      rwa [cylOfExponents_pathExponents E s])]
  have e (s : Segment) : physicalSystem (pathExponents E s) = pathCylinder E s.1 :=
    cylOfExponents_pathExponents E s
  refine ⟨pathExponents E,fun _ => rfl,z,?_,D,?_,?_,?_⟩
  · intro s
    have h := pathExponents_A E s
    rw [(z s).1,sub_zero,pathA,hb,sub_zero] at h
    exact h
  · intro s x h
    have i : x ∈ fiber (cylOfExponents (pathExponents E s)) := h
    unfold D
    rw [dite_eq_left i]
    exact radialLaw_of_fiber (pathExponents E s) ho.le i (dec s x i)
  · simp_rw [e]
    exact path_compact_of_decreasing E ho.le dec D eq
  · simp_rw [e]
    rintro ⟨s,x⟩ hx
    exact (path_continuity_and_second E ho.le dec D eq s x hx).1

/-- Theorem 2(ii), in the stronger form for every median-normalized
radial solution with Morse index one, including both open ends. -/
theorem uniform_radial_gap_unconditional (n : ℕ) (α : ℝ) (ho : α < 2) :
    sSup (branch n α) < 1 := by
  rcases (branch n α).eq_empty_or_nonempty with e | ne
  · simp [e,Real.sSup_empty]
  obtain ⟨_,_,_,D,_⟩ := ne
  exact uniform_radial_gap_of_segments ho fun E a b c => ⟨interior E b c (a.trans_lt ho) D⟩

/-- The same result for the Euclidean normalized optimizers. -/
theorem uniform_extremizer_gap (n : ℕ) (α : ℝ) (ho : α < 2) :
    sSup (Set.range (Extremizer.value (n:=n) (α:=α))) < 1 := by
  by_cases h : Nonempty (Extremizer n α)
  · obtain ⟨z⟩ := h
    exact Extremizer.uniform_of_segments ho fun E a b c =>
      ⟨interior E b c (a.trans_lt ho) z.D⟩
  · have e : Set.range (Extremizer.value (n:=n) (α:=α)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨w,_⟩
      exact h ⟨w⟩
    simp [e,Real.sSup_empty]

/-- The two Euler rows and optimality in Euclidean space. Neither
monotonicity nor a law on the spectral spaces is an input. -/
structure Physical (n : ℕ) (α : ℝ) where
  E : Exponents n
  order : E.α = α
  left : E.β = 0
  right : E.γ = 0
  x : Fields
  sol : x ∈ fiber (physicalSystem E)
  opt : ∃ c > 0, ∃ d > 0, E.extremal (Euclidean.pair E (fields x) c d)

namespace Physical
variable (z : Physical n α) (ho : α < 2)

def extremizer (ho : α < 2) : Extremizer n α :=
  let dec := decreasing z.E z.left z.right z.x z.sol
  ⟨z.E,z.order,z.left,z.right,z.x,z.sol,dec,
    radialOfFiber z.E (z.order.trans_lt ho).le z.sol dec,
    radialLaw_of_fiber z.E (z.order.trans_lt ho).le z.sol dec,z.opt⟩

def scaled (ho : α < 2) := (z.extremizer ho).value

include ho in
theorem extract (seq : ℕ → Physical n α)
    (l : Tendsto (fun i => (seq i).E.p) atTop (𝓝 1) ∨
      Tendsto (fun i => (seq i).E.r) atTop (𝓝 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (EdgeLimit (fun j => (seq (φ j)).scaled ho)) :=
  Extremizer.edge_of_extremizers ho (fun i => (seq i).extremizer ho) l

include ho in
theorem uniform (n : ℕ) : sSup (Set.range (fun y : Physical n α => y.scaled ho)) < 1 := by
  rcases (Set.range (fun y : Physical n α => y.scaled ho)).eq_empty_or_nonempty with e | ne
  · simp [e,Real.sSup_empty]
  refine lt_of_le_of_lt (csSup_le ne ?_) (uniform_extremizer_gap n α ho)
  rintro _ ⟨y,rfl⟩
  exact le_csSup (show BddAbove (Set.range (Extremizer.value (n:=n) (α:=α))) from
    ⟨1,by rintro _ ⟨w,rfl⟩; exact (w.point ho).gap.le⟩) ⟨y.extremizer ho,rfl⟩

end Physical
end WholeBranch

section FixedOrder
variable {n : ℕ} {α : ℝ} {g : ℕ → ℝ}

/-- Extraction with the dimension, order, limiting density and differential
identity all tied to the same witness of the spectral limit. -/
def Identified (n : ℕ) (α : ℝ) (g : ℕ → ℝ) : Prop :=
  ∃ e : EdgeLimit g, e.n = n ∧ e.α = α ∧
    let ρ := fun t => exp ((n:ℝ)*t) * e.W t
    let B := fun t => exp (((n:ℝ)-α)*t) * e.V (exp t)
    let k := seriesLag n α ((n:ℝ)-α) 0
    (∫ t, ρ t) = 1 ∧ B = revConv k ρ ∧
    (∀ᵐ t, HasDerivAt B (ρ t + revConv (LeftEdge.residual k) (deriv ρ) t) t) ∧
    ContDiff ℝ 1 e.W

theorem identified_extraction {q ω : ℝ} {d : Shells n α q ω}
    (L : d.Laws g) (r : d.Regular) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Identified n α (g ∘ φ) := by
  obtain ⟨C,pc,δ,pd,e⟩ := r.cut.envelope
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  let ψ := fun j => j + N
  have m : StrictMono ψ := fun _ _ a => Nat.add_lt_add_right a _
  have l : (d.subseq ψ m).Laws (g ∘ ψ) :=
    ⟨L.D ∘ ψ,L.m ∘ ψ,L.coord ∘ ψ,fun j => L.left (ψ j),fun j => L.right (ψ j),
      fun j => L.mass (ψ j),fun j => L.kernel (ψ j),fun j => L.morse (ψ j),
      fun j => L.value (ψ j)⟩
  have b : (d.subseq ψ m).Tail C δ := fun j => h (ψ j) (Nat.le_add_left _ _)
  obtain ⟨s⟩ := Shells.select b pc pd
  refine ⟨ψ ∘ s.φ,m.comp s.strict,s.edge l,rfl,rfl,s.balance.2,s.Vscale,?_,
    (show ContDiff ℝ 1 s.W from contDiff_const.mul s.smooth)⟩
  change ∀ᵐ t, HasDerivAt (fun t => exp (((n:ℝ)-α)*t)*s.V (exp t))
    (s.ρ t + revConv (LeftEdge.residual (seriesLag n α ((n:ℝ)-α) 0)) (deriv s.ρ) t) t
  rw [s.Vscale]
  exact s.balance.1

theorem Point.identifiedP (x : ℕ → Point n α)
    (l : Tendsto (fun j => (x j).p.P) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Identified n α (fun j => (x (φ j)).value) :=
  identified_extraction (Cylinder.laws (fun i => (x i).params.cylinder (x i).rows)
    l (fun i => (x i).D) (fun i => (x i).params.law (x i).rows (x i).law)
    (fun i => ((x i).params.morse (x i).rows (x i).law (x i).variation).1))
    (Cylinder.regular (fun i => (x i).params.cylinder (x i).rows) l)

theorem Physical.identified (ho : α < 2) (seq : ℕ → Physical n α)
    (l : Tendsto (fun i => (seq i).E.p) atTop (𝓝 1) ∨
      Tendsto (fun i => (seq i).E.r) atTop (𝓝 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Identified n α (fun j => (seq (φ j)).scaled ho) := by
  let x := fun i => ((seq i).extremizer ho).point ho
  rcases l with h | h
  · exact Point.identifiedP x
      (Extremizer.divergent (fun i => (Riesz.steinWeiss (seq i).E.admissible).p_gt) h)
  · have e : Tendsto (fun i => (x i).swap.p.P) atTop atTop :=
      Extremizer.divergent (fun i => (Riesz.steinWeiss (seq i).E.admissible).r_gt) h
    simpa only [Point.swap_value] using! Point.identifiedP (fun i => (x i).swap) e

end FixedOrder

section BareData
open Global (Exponents)
open TailsAndChart (Fields fields fiber)
open SegmentProof (optimizerOfFields physicalPairOfFields)
open SecantSpectrum (surface)
variable {n : ℕ} {α : ℝ}

/-- The two powers of an unrolled Euler pair really are the functions
tested by Euclidean optimality. -/
private theorem unrolled_power {u : ZeroAtInftyContinuousMap ℝ ℝ}
    {a P : ℝ} (h : a * (P+1) = n) (p : ∀ t, 0 < u t) (c : ℝ) (y : Global.Space n) :
    Euclidean.lift n a P c u y = c * SecantSpectrum.unroll a u ‖y‖ ^ P := by
  have e : (a-(n:ℝ))*log ‖y‖ = -(a*log ‖y‖)*P := by
    linear_combination log ‖y‖ * h
  rw [Euclidean.lift,Euclidean.density,SecantSpectrum.unroll,
    Real.mul_rpow (exp_pos _).le (p _).le,←Real.exp_mul,e,mul_assoc]

def Physical.of_optimizer (E : Exponents n) (h : E.α = α) (hb : E.β = 0) (hg : E.γ = 0)
    (x : Fields) (sol : x ∈ fiber (physicalSystem E))
    (he : E.extremal (optimizerOfFields E x)) : Physical n α := by
  let U := (physicalPairOfFields E x).1
  let M := ∫ y, U y ^ (E.P + 1)
  have k := Riesz.steinWeiss E.admissible
  have hp := zero_lt_one.trans k.p_gt
  have pos : 0 < M := by
    have q (y : Global.Space n) : 0 < U y := by
      simp only [U,physicalPairOfFields,Secant.physical,Secant.factor,hb,neg_zero,
        Real.rpow_zero,one_mul,SecantSpectrum.unroll]
      exact mul_pos (exp_pos _) (sol.2.1.pos _)
    have m : 0 ≤ M := integral_nonneg fun y => (rpow_pos_of_pos (q y) _).le
    refine m.lt_of_ne ?_
    intro eq
    have i := he.1.2.2.1
    change (∫ y, |M^(-(1/E.p)) * U y ^ E.P| ^ E.p) = 1 at i
    simp only [←eq,Real.zero_rpow (neg_ne_zero.mpr (one_div_pos.mpr hp).ne'),zero_mul,
      abs_zero,Real.zero_rpow hp.ne',integral_zero] at i
    exact zero_ne_one i
  refine ⟨E,h,hb,hg,x,sol,M^(-(1/E.p)),rpow_pos_of_pos pos _,
    M^(-(1/E.r)),rpow_pos_of_pos pos _,?_⟩
  have a : E.a * (E.P+1) = n := div_mul_cancel₀ _ (add_pos k.P_pos zero_lt_one).ne'
  have b : E.b * (E.Q+1) = n := div_mul_cancel₀ _ (add_pos k.Q_pos zero_lt_one).ne'
  have eq : Euclidean.pair E (fields x) (M^(-(1/E.p))) (M^(-(1/E.r))) =
      optimizerOfFields E x := by
    have i := unrolled_power (u:=x.1) a sol.2.1.pos
    have j := unrolled_power (u:=x.2) b sol.2.2.1.pos
    simp only [Euclidean.pair,fields,optimizerOfFields,M,U,physicalPairOfFields,
      Secant.physical,Secant.factor,hb,hg,sub_zero,neg_zero,Real.rpow_zero,one_mul]
    exact Prod.ext (funext (i _)) (funext (j _))
  rwa [eq]

/-- No optimum or spectral assumptions are required for the two valley rows. -/
theorem sublinear_data (E : Exponents n) (hb : E.β = 0) (hg : E.γ = 0)
    (ho : E.α < 2) (small : E.Q ≤ 1) :
    Strip n E.α E.a E.b ((surface n).real univ) E.P E.Q ∧
    ∀ x ∈ fiber (physicalSystem E),
      Sol n E.α E.a E.b ((surface n).real univ) E.P E.Q x.1 x.2 := by
  have p := physical_params E hb hg ho
  constructor
  · simpa only [physicalSystem,hb,hg,sub_zero] using p.strip small
  intro x hx
  have r := rows_of_fiber hx (decreasing E hb hg _ hx)
  have s := p.solution r
  change Sol n E.α (E.a-E.β) (E.b-E.γ) _ E.P E.Q x.1 x.2 at s
  rwa [hb,hg,sub_zero,sub_zero] at s

/-- Index and energy in the physical fiber at the actual Morse threshold. -/
theorem index_energy_of_fiber (E : Exponents n) (hb : E.β = 0) (hg : E.γ = 0)
    (ho : E.α < 2) (small : E.Q ≤ 1) :
    let τ := (Real.sqrt (E.P*E.Q))⁻¹
    let ω := (surface n).real univ
    ∃ A ≥ 0, ∀ x ∈ fiber (physicalSystem E), ∃ (T : Op) (m : ℕ),
      Riesz.Represents T (adjKernel E.P E.Q x.1 x.2 (lag n E.α E.a E.b ω)) ∧ Index T τ m ∧
      1 ≤ m ∧ Joint.S E.P x.1 ≤ (8 * Cost n E.α E.a E.b ω E.P E.Q / (1 - τ^2)) * m ∧
      (m:ℝ) ≤ (A / (τ/2)^2) * Joint.S E.P x.1 := by
  intro τ ω
  obtain ⟨p,d⟩ := sublinear_data E hb hg ho small
  have q : τ ∈ Ioo (0:ℝ) 1 := (physical_params E hb hg ho).threshold
  obtain ⟨A,a,r⟩ := p.index_energy q.1 q.2
  exact ⟨A,a,fun x hx => r _ _ (d x hx)⟩

end BareData

section Median
open TailsAndChart (median)
variable {n : ℕ} {α a b ω P Q F η : ℝ} {u v : ℝ → ℝ}

private theorem halves (d : Sol n α a b ω P Q u v)
    (m : median (fun t => u t ^ (P+1)) = 0) :
    Joint.S P u = 2 * (∫ t in Iic (0:ℝ), u t ^ (P+1)) ∧
    Joint.S P u = 2 * (∫ t in Ioi (0:ℝ), u t ^ (P+1)) := by
  have hm : MorseCompactness.medianIntegral (fun t => u t ^ (P+1)) 0 = 0 := by
    simpa only [MorseCompactness.medianIntegral,sub_zero,median] using m
  rw [MorseCompactness.medianIntegral_eq (energy_int d.hu),
    ←integral_Iic_eq_integral_Iio] at hm
  rw [Joint.S,←integral_add_compl measurableSet_Iic (energy_int d.hu) (s:=Iic (0:ℝ)),
    compl_Iic]
  constructor <;> linarith

variable (h : Strip n α a b ω P Q)

include h in
private theorem median_control (d : Sol n α a b ω P Q u v)
    (m : median (fun t => u t ^ (P+1)) = 0)
    (V : Crossing n α a b ω P Q F η) (f : 1 ≤ F) (l : u 0 < η/F) :
    Joint.S P u ≤ (2 * (F * cap n ω P Q ^ P) * (∫ t, shape (a/2) (a*Q/2) t)) * u 0 := by
  have pf := zero_lt_one.trans_le f
  have c := rpow_pos_of_pos h.cap_pos P
  have i := shape_integrable (half_pos h.ha) (half_pos (mul_pos h.ha h.q))
  let H := F * cap n ω P Q ^ P * u 0
  have ph : 0 < H := mul_pos (mul_pos pf c) (d.hu.pos _)
  have b (S : Set ℝ) (s : MeasurableSet S) (e : Joint.S P u = 2 * ∫ t in S, u t ^ (P+1))
      (lo : ∀ t ∈ S, u t ≤ F * shape (a/2) (a*Q/2) t * u 0) :
      Joint.S P u ≤ (2 * (F * cap n ω P Q ^ P) * (∫ t, shape (a/2) (a*Q/2) t)) * u 0 := by
    have k : (∫ t in S, u t ^ (P+1)) ≤ ∫ t, H * shape (a/2) (a*Q/2) t := by
      refine le_trans (setIntegral_mono_on (energy_int d.hu).integrableOn
        (i.const_mul H).integrableOn s ?_) (setIntegral_le_integral (i.const_mul H)
          (ae_of_all _ fun _ => (mul_pos ph (exp_pos _)).le))
      intro t ht
      rw [Real.rpow_add_one (d.hu.pos t).ne']
      exact (mul_le_mul (rpow_le_rpow (d.hu.pos _).le (h.maxima d t).1 h.p.le)
        (lo t ht) (d.hu.pos _).le c.le).trans_eq (by dsimp only [H]; ring)
    rw [integral_const_mul] at k
    exact e.trans_le ((mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold H; ring))
  by_cases hit : ∃ x ≤ (0:ℝ), η ≤ u x
  · obtain ⟨x,hx,mx⟩ := hit
    have r (t) (ht : t ∈ Ici (0:ℝ)) : u t ≤ η :=
      le_of_not_ge fun k => l.not_ge (V.floor h f d mx k ⟨hx,ht⟩)
    rcases V u v d _ isPreconnected_Ici r with g | g
    · refine b _ measurableSet_Ioi (halves d m).2 ?_
      intro t ht
      have t0 := (mem_Ioi.mp ht).le
      simpa only [shape,min_eq_right t0,max_eq_left t0,mul_zero,zero_sub,neg_mul,sub_zero]
        using g 0 self_mem_Ici t t0 t0
    exfalso
    exact impossible_tail (F:=F) (M:=cap n ω P Q) (r:=0) (half_pos h.ha)
      (d.hu.pos 0) (fun s hs => (g 0 self_mem_Ici s hs hs).trans
        (mul_le_mul_of_nonneg_left (h.maxima d s).1 (mul_pos pf (exp_pos _)).le))
  · have r (t) (ht : t ∈ Iic (0:ℝ)) : u t ≤ η := le_of_not_ge fun k => hit ⟨t,ht,k⟩
    rcases V u v d _ isPreconnected_Iic r with g | g
    · exfalso
      refine impossible_tail (F:=F) (M:=cap n ω P Q) (r:=0)
        (half_pos (mul_pos h.ha h.q)) (d.hu.pos 0) ?_
      intro s hs
      have z := g (-s) (neg_nonpos.mpr hs) 0 self_mem_Iic (neg_nonpos.mpr hs)
      rw [zero_sub,neg_neg] at z
      rw [sub_zero]
      exact z.trans (mul_le_mul_of_nonneg_left (h.maxima d _).1 (mul_pos pf (exp_pos _)).le)
    refine b _ measurableSet_Iic (halves d m).1 ?_
    intro t ht
    simpa only [shape,min_eq_left (mem_Iic.mp ht),max_eq_right (mem_Iic.mp ht),mul_zero,
      sub_zero,zero_sub,neg_mul_neg] using g t ht 0 self_mem_Iic ht

include h in
/-- Median pinning forces a positive height without any energy upper bound.
Otherwise one whole half-line is in a single valley, contradicting
the uniform positive energy forced by the first singular value. -/
theorem Strip.median_hit :
    ∃ δ > 0, ∀ u v, Sol n α a b ω P Q u v → median (fun t => u t ^ (P+1)) = 0 → δ ≤ u 0 := by
  obtain ⟨F,f,η,p,V⟩ := h.travel
  obtain ⟨A,pa,k⟩ := h.index_energy (by norm_num : 0 < (1:ℝ)/2) (by norm_num)
  let B := A / (1/2/2)^2
  let C := 2 * (F * cap n ω P Q ^ P) * (∫ t, shape (a/2) (a*Q/2) t)
  have pf := zero_lt_one.trans_le f
  have pb : 0 ≤ B := by unfold B; positivity
  have pc : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (mul_pos pf
    (rpow_pos_of_pos h.cap_pos _)).le) (integral_nonneg fun _ => (exp_pos _).le)
  have e : 0 < B*C+1 := by positivity
  refine ⟨min (η/F) (1/(B*C+1)),lt_min (div_pos p pf) (one_div_pos.mpr e),?_⟩
  intro u v d m
  by_contra! z
  obtain ⟨x,y⟩ := lt_min_iff.mp z
  obtain ⟨_,j,_,_,pj,_,upper⟩ := k u v d
  have lo : 1 ≤ B * Joint.S P u := (show (1:ℝ) ≤ (j:ℝ) by exact_mod_cast pj).trans upper
  have l : 1 ≤ B * (C * u 0) := lo.trans (mul_le_mul_of_nonneg_left
    (median_control h d m V f x) pb)
  have a₀ := (lt_div_iff₀ e).mp y
  linarith [d.hu.pos 0]

end Median

section CenteredCompactness

open Global (Exponents)
open SecantSpectrum (surface)
open TailsAndChart (Fields fields fiber median)
variable {n : ℕ} {α a b ω P Q δ E : ℝ}

theorem Strip.median_limit (h : Strip n α a b ω P Q) {x : ℕ → Fields} {z : Fields}
    (pe : 0 < E) (pd : 0 < δ)
    (d : ∀ i, Sol n α a b ω P Q (x i).1 (x i).2) (zero : ∀ i, δ ≤ (x i).1 0)
    (en : ∀ i, Joint.S P (x i).1 ≤ E) (l : Tendsto x atTop (𝓝 z))
    (m : ∀ i, median (fun t => (x i).1 t ^ (P+1)) = 0) :
    median (fun t => z.1 t ^ (P+1)) = 0 := by
  have lu (t : ℝ) : Tendsto (fun i => (x i).1 t) atTop (𝓝 (z.1 t)) :=
    (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp
      (continuousAt_fst.tendsto.comp l)).tendsto_at t
  obtain ⟨C,_,k,pk,W⟩ := h.localized pe pd (add_pos h.p zero_lt_one)
  have i : Integrable (fun t : ℝ => C * exp (-k*|t|)) := by
    refine ((shape_integrable pk pk).const_mul C).congr (ae_of_all _ fun t => ?_)
    change C * shape k k t = _
    rw [shape,show k*min t 0 - k*max t 0 = -k*|t| by
      rcases le_total t 0 with g | g
      · rw [min_eq_left g,max_eq_right g,abs_of_nonpos g]; ring
      rw [min_eq_right g,max_eq_left g,abs_of_nonneg g]; ring]
  have ms : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  have r : Tendsto (fun j => median (fun t => (x j).1 t ^ (P+1))) atTop
      (𝓝 (median (fun t => z.1 t ^ (P+1)))) := by
    unfold median
    refine tendsto_integral_of_dominated_convergence _
      (fun j => ms.aestronglyMeasurable.mul (energy_int (d j).hu).aestronglyMeasurable) i
      (fun j => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
    · have b : |Real.sign t| ≤ 1 := by
        rcases Real.sign_apply_eq t with e | e | e <;> simp [e]
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (rpow_pos_of_pos ((d j).hu.pos t) _).le]
      exact (mul_le_of_le_one_left (rpow_pos_of_pos ((d j).hu.pos t) _).le b).trans
        (W _ _ (d j) (zero j) (en j) t)
    · exact ((Real.continuousAt_rpow_const _ _ (Or.inr (add_pos h.p zero_lt_one).le)).tendsto.comp
        (lu t)).const_mul _
  exact tendsto_nhds_unique r (tendsto_const_nhds.congr (fun j => (m j).symm))

theorem SphereParams.fiber_of_limit {p : TailsAndChart.Cylinder} {z : Fields}
    (h : SphereParams n α p)
    (r : RadialRows (reduced n α p.A p.B ((surface n).real univ) p.P p.Q) (fields z))
    (m : median (fun t => z.1 t ^ (p.P+1)) = 0) : z ∈ fiber p := by
  refine ⟨⟨r.eq.trans ?_,m⟩,r.u,r.v,r.u0,r.v0⟩
  apply Prod.ext
  · ext t
    simp only [TailsAndChart.T,reduced,TailsAndChart.conv,zero_mul,exp_zero,one_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne 0] with x hx
    rw [h.series hx,lag]
  · ext t
    simp only [TailsAndChart.T,reduced,TailsAndChart.convRev]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne 0] with x hx
    rw [h.series hx,lag]

/-- The energy sublevels on the physical sublinear fiber are compact in
the original median gauge. No further translation is required. -/
theorem compact_energy_of_fiber (e : Exponents n) (hb : e.β = 0) (hg : e.γ = 0)
    (ho : e.α < 2) (small : e.Q ≤ 1) (R : ℝ) :
    IsCompact {x ∈ fiber (physicalSystem e) | Joint.S e.P x.1 ≤ R} := by
  have p := physical_params e hb hg ho
  have h := p.strip small
  have pr : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨c,pc,k⟩ := h.median_hit
  apply IsSeqCompact.isCompact
  intro x hx
  have sol (j) := p.solution (rows_of_fiber (hx j).1 (decreasing e hb hg _ (hx j).1))
  have med (j) : median (fun t => (x j).1 t ^ (e.P+1)) = 0 := (hx j).1.1.2
  have l (j) := k _ _ (sol j) (med j)
  have en (j) : Joint.S e.P (x j).1 ≤ max R 1 := (hx j).2.trans (le_max_left _ _)
  obtain ⟨z,_,φ,m,lim⟩ := (h.precompact pr pc).tendsto_subseq (x:=x)
    (fun j => subset_closure ⟨sol j,l j,en j⟩)
  obtain ⟨r,w,_⟩ := h.strong pr pc (x:=x ∘ φ) (fun j => sol (φ j)) (fun j => l (φ j))
    (fun j => en (φ j)) lim
  have b := h.median_limit pr pc (x:=x ∘ φ) (fun j => sol (φ j)) (fun j => l (φ j))
    (fun j => en (φ j)) lim (fun j => med (φ j))
  exact ⟨z,⟨p.fiber_of_limit r b,le_of_tendsto w (Eventually.of_forall fun j =>
    (hx (φ j)).2)⟩,φ,m,lim⟩

/-- The physical fixed-exponent version of the global bounded-index
compactness theorem. The limit is itself a positive, centered solution. -/
theorem bounded_index_of_fiber (e : Exponents n) (hb : e.β = 0) (hg : e.γ = 0)
    (ho : e.α < 2) (small : e.Q ≤ 1) (idx : Fields → ℕ)
    (count : ∀ x ∈ fiber (physicalSystem e), ∃ T : Op,
      Riesz.Represents T (adjKernel e.P e.Q x.1 x.2
        (lag n e.α e.a e.b ((surface n).real univ))) ∧
      Index T (Real.sqrt (e.P*e.Q))⁻¹ (idx x))
    {m : ℕ} {z : ℕ → Fields} (mem : ∀ i, z i ∈ fiber (physicalSystem e))
    (bound : ∀ i, idx (z i) ≤ m) :
    ∃ x ∈ fiber (physicalSystem e), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 x) := by
  obtain ⟨h,sol⟩ := sublinear_data e hb hg ho small
  have t := (physical_params e hb hg ho).threshold
  exact bounded_index_compactness h t.1 t.2 (fiber (physicalSystem e))
    (fun x => x.1) (fun x => x.2) idx sol count (compact_energy_of_fiber e hb hg ho small)
    mem bound

end CenteredCompactness

section BareExtremizers
open Global (Exponents Pair)
open SegmentProof
variable {n : ℕ} {α : ℝ}

/-- The representative of the given unit extremizer lies on its own
common orbit. Both components use the same center and dilation. -/
theorem normalize_extremal (E : Exponents n) (a : E.α = α) (b : E.β = 0) (c : E.γ = 0)
    {f : Pair n} (o : E.extremal f) :
    ∃ z : Physical n α, z.E = E ∧ E.extremal (optimizerOfFields E z.x) ∧
      E.orbit ((n:ℝ)/E.p) ((n:ℝ)/E.r) (optimizerOfFields E z.x) f := by
  have u := (extremal_to_solves_unconditional E o).1
  obtain ⟨y,U,V,hU,hV,rU,rV,sU,sV,dU,dV⟩ := CenterProof.unweighted_centering E b c u
  obtain ⟨x,hx,ρ,p,l,r⟩ := center_solves_to_fiber E u hU hV rU rV
    (by simpa only [b,c] using sU) (by simpa only [b,c] using sV) dU dV
  obtain ⟨opt,orb⟩ := optimizerOfFields_extremal_and_orbit_of_solves_orbit E hx o
    ⟨ρ,p,y,fun h => False.elim (by rw [b,c,add_zero] at h; exact lt_irrefl _ h),l,r⟩
  exact ⟨Physical.of_optimizer E a b c x hx opt,rfl,opt,orb⟩

/-- Extraction from the original Euclidean functions, without a choice
of Euler representatives, median scales or spectral data in the inputs. -/
theorem extract_of_extremal (ho : α < 2) (E : ℕ → Exponents n) (f : ℕ → Pair n)
    (a : ∀ i, (E i).α = α) (b : ∀ i, (E i).β = 0) (c : ∀ i, (E i).γ = 0)
    (o : ∀ i, (E i).extremal (f i))
    (l : Tendsto (fun i => (E i).p) atTop (𝓝 1) ∨ Tendsto (fun i => (E i).r) atTop (𝓝 1)) :
    ∃ z : ℕ → Physical n α,
      (∀ i, (z i).E = E i ∧ (E i).extremal (optimizerOfFields (E i) (z i).x) ∧
        (E i).orbit ((n:ℝ)/(E i).p) ((n:ℝ)/(E i).r) (optimizerOfFields (E i) (z i).x) (f i)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Identified n α (fun j => (z (φ j)).scaled ho) := by
  choose z ez using fun i => normalize_extremal (E i) (a i) (b i) (c i) (o i)
  refine ⟨z,ez,Physical.identified ho z ?_⟩
  simpa only [fun i => (ez i).1] using l

/-- A single constant works before any extremizer or exponent is chosen. -/
theorem uniform_gap_of_extremal (n : ℕ) (ho : α < 2) :
    ∃ b < (1:ℝ), ∀ (E : Exponents n) (f : Pair n), E.α = α → E.β = 0 → E.γ = 0 →
      E.extremal f → ∃ z : Physical n α, z.E = E ∧
        E.orbit ((n:ℝ)/E.p) ((n:ℝ)/E.r) (optimizerOfFields E z.x) f ∧ z.scaled ho ≤ b := by
  refine ⟨_,Physical.uniform ho n,?_⟩
  intro E f a b c o
  obtain ⟨z,h,_,r⟩ := normalize_extremal E a b c o
  refine ⟨z,h,r,le_csSup ?_ (mem_range_self z)⟩
  refine ⟨1,?_⟩
  rintro _ ⟨w,rfl⟩
  exact ((w.extremizer ho).point ho).gap.le

end BareExtremizers

end HlsLean.EdgeExtraction

#print axioms HlsLean.EdgeExtraction.CenterProof.pot
#print axioms HlsLean.EdgeExtraction.CenterProof.pot_nonneg
#print axioms HlsLean.EdgeExtraction.CenterProof.hls_real
#print axioms HlsLean.EdgeExtraction.CenterProof.memLp_between
#print axioms HlsLean.EdgeExtraction.CenterProof.memLp_of_memLp_of_bound
#print axioms HlsLean.EdgeExtraction.CenterProof.memLp_norm_rpow_exact
#print axioms HlsLean.EdgeExtraction.CenterProof.pot_rpow_sub_le
#print axioms HlsLean.EdgeExtraction.CenterProof.phiOp
#print axioms HlsLean.EdgeExtraction.CenterProof.contraction_step
#print axioms HlsLean.EdgeExtraction.CenterProof.picard_lift_memLp
#print axioms HlsLean.EdgeExtraction.CenterProof.exists_tail_split
#print axioms HlsLean.EdgeExtraction.CenterProof.unweighted_contraction_lift
#print axioms HlsLean.EdgeExtraction.CenterProof.ball_kernel_memLp
#print axioms HlsLean.EdgeExtraction.CenterProof.compl_ball_kernel_memLp
#print axioms HlsLean.EdgeExtraction.CenterProof.conv_cont_bdd
#print axioms HlsLean.EdgeExtraction.CenterProof.pot_cont_bdd_of_straddle
#print axioms HlsLean.EdgeExtraction.CenterProof.pot_cont_bdd_of_memLp_top
#print axioms HlsLean.EdgeExtraction.CenterProof.unweighted_bootstrap_cont
#print axioms HlsLean.EdgeExtraction.CenterProof.regular_of_solves_unweighted
#print axioms HlsLean.EdgeExtraction.CenterProof.bad0
#print axioms HlsLean.EdgeExtraction.CenterProof.defect0
#print axioms HlsLean.EdgeExtraction.CenterProof.isOpen_bad0
#print axioms HlsLean.EdgeExtraction.CenterProof.measurableSet_bad0
#print axioms HlsLean.EdgeExtraction.CenterProof.measurable_defect0
#print axioms HlsLean.EdgeExtraction.CenterProof.defect0_eq
#print axioms HlsLean.EdgeExtraction.CenterProof.defect0_range
#print axioms HlsLean.EdgeExtraction.CenterProof.finite_energyMeasure_of_memLp
#print axioms HlsLean.EdgeExtraction.CenterProof.source0_eq
#print axioms HlsLean.EdgeExtraction.CenterProof.X0_eq
#print axioms HlsLean.EdgeExtraction.CenterProof.row_diff0
#print axioms HlsLean.EdgeExtraction.CenterProof.pointwise_defect0
#print axioms HlsLean.EdgeExtraction.CenterProof.small_weak_unweighted
#print axioms HlsLean.EdgeExtraction.CenterProof.strict_one_side
#print axioms HlsLean.EdgeExtraction.CenterProof.strong_dichotomy_unweighted
#print axioms HlsLean.EdgeExtraction.CenterProof.no_nonzero_period
#print axioms HlsLean.EdgeExtraction.CenterProof.reflectMovingPlane_add_right
#print axioms HlsLean.EdgeExtraction.CenterProof.reflectMovingPlane_neg_arg
#print axioms HlsLean.EdgeExtraction.CenterProof.reflectMovingPlane_comp_shift
#print axioms HlsLean.EdgeExtraction.CenterProof.unweighted_plane_symmetry_of_gain
#print axioms HlsLean.EdgeExtraction.CenterProof.coord_flip_neg
#print axioms HlsLean.EdgeExtraction.CenterProof.physicalFacts_of_radial
#print axioms HlsLean.EdgeExtraction.CenterProof.unweighted_solutions
#print axioms HlsLean.EdgeExtraction.CenterProof.unweighted_centering
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorβ
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorγ
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorβ_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorγ_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorβ_lt_half_alpha
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchorγ_lt_half_alpha
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchor_weights_sum_lt
#print axioms HlsLean.EdgeExtraction.SegmentProof.anchor_weights_zero
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathA
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathB
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathβ
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathγ
#print axioms HlsLean.EdgeExtraction.SegmentProof.patha
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathb
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathP
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathQ
#print axioms HlsLean.EdgeExtraction.SegmentProof.cylOfExponents
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathCylinder
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathA_add_pathB
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathA_pos
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathB_pos
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathβ_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathγ_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathβ_add_pathγ_lt
#print axioms HlsLean.EdgeExtraction.SegmentProof.patha_pos
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathb_pos
#print axioms HlsLean.EdgeExtraction.SegmentProof.patha_add_pathb_lt_n
#print axioms HlsLean.EdgeExtraction.SegmentProof.patha_lt_n
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathb_lt_n
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_P
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_Q
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_a
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_b
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_A
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_B
#print axioms HlsLean.EdgeExtraction.SegmentProof.cylOfExponents_pathExponents
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathExponents_unweighted
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathCylinder_contDiffAt
#print axioms HlsLean.EdgeExtraction.SegmentProof.pathCylinder_continuous_params
#print axioms HlsLean.EdgeExtraction.SegmentProof.haarKernel_eq_sphericalLag
#print axioms HlsLean.EdgeExtraction.SegmentProof.surface_real_univ_pos
#print axioms HlsLean.EdgeExtraction.SegmentProof.cylOfExponents_kernels
#print axioms HlsLean.EdgeExtraction.SegmentProof.measurable_sphericalLag
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiber_regular_and_energy
#print axioms HlsLean.EdgeExtraction.SegmentProof.physicalPairOfFields
#print axioms HlsLean.EdgeExtraction.SegmentProof.optimizerOfFields
#print axioms HlsLean.EdgeExtraction.SegmentProof.lintegral_radial_log
#print axioms HlsLean.EdgeExtraction.SegmentProof.row_of_cyl_conv
#print axioms HlsLean.EdgeExtraction.SegmentProof.solves_of_fiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.FiberDecreasing
#print axioms HlsLean.EdgeExtraction.SegmentProof.UnweightedCentering
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberDecreasing_of_unweightedCentering
#print axioms HlsLean.EdgeExtraction.SegmentProof.firstMarginal_props
#print axioms HlsLean.EdgeExtraction.SegmentProof.radial_lintegral
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_exp
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_measurable
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_law
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_bilinear
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_triangles
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiberKernel_condOp_compact_repr
#print axioms HlsLean.EdgeExtraction.SegmentProof.radialOfFiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.radialLaw_of_fiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.expPullEquiv
#print axioms HlsLean.EdgeExtraction.SegmentProof.expPullEquiv_ae
#print axioms HlsLean.EdgeExtraction.SegmentProof.representsGen_expPull_conj
#print axioms HlsLean.EdgeExtraction.SegmentProof.logWeightEquiv
#print axioms HlsLean.EdgeExtraction.SegmentProof.logConjOfFiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.representsGen_radialOfFiber_logConj
#print axioms HlsLean.EdgeExtraction.SegmentProof.angularMass_bounds
#print axioms HlsLean.EdgeExtraction.SegmentProof.sphericalLag_mono_params
#print axioms HlsLean.EdgeExtraction.SegmentProof.sphericalLag_tilted
#print axioms HlsLean.EdgeExtraction.SegmentProof.sphericalLag_rev
#print axioms HlsLean.EdgeExtraction.SegmentProof.sphericalLag_pos_of_ne
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_kernel_props
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiber_comparison_bounds
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_uniform_sup_and_energy
#print axioms HlsLean.EdgeExtraction.SegmentProof.unif_majorant_pointwise
#print axioms HlsLean.EdgeExtraction.SegmentProof.c0_abs_sub_le_dist
#print axioms HlsLean.EdgeExtraction.SegmentProof.c0_vanish_of_pow
#print axioms HlsLean.EdgeExtraction.SegmentProof.representsGen_radialOfFiber_logConj_adj
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_L_fwd_unif_sepRegion
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_S_op_tendsto_P
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_S_op_tendsto_Q
#print axioms HlsLean.EdgeExtraction.SegmentProof.MatchesRadial
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_continuity_and_second
#print axioms HlsLean.EdgeExtraction.SegmentProof.represents_lpMeasureCast
#print axioms HlsLean.EdgeExtraction.SegmentProof.lpMeasureCast_ae
#print axioms HlsLean.EdgeExtraction.SegmentProof.tailsMedian_eq_medianIntegral
#print axioms HlsLean.EdgeExtraction.SegmentProof.radialLaw_log_second_bound
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_radial_log_second_bound
#print axioms HlsLean.EdgeExtraction.SegmentProof.fiber_pathCylinder_iff
#print axioms HlsLean.EdgeExtraction.SegmentProof.second_on_graph
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_second_seq_tendsto
#print axioms HlsLean.EdgeExtraction.SegmentProof.path_compact_of_decreasing
#print axioms HlsLean.EdgeExtraction.Coord
#print axioms HlsLean.EdgeExtraction.exponential
#print axioms HlsLean.EdgeExtraction.offset
#print axioms HlsLean.EdgeExtraction.radial
#print axioms HlsLean.EdgeExtraction.LogChart
#print axioms HlsLean.EdgeExtraction.logChart
#print axioms HlsLean.EdgeExtraction.LogChart.unit
#print axioms HlsLean.EdgeExtraction.LogChart.transport
#print axioms HlsLean.EdgeExtraction.ShellLaw
#print axioms HlsLean.EdgeExtraction.ShellLaw.X
#print axioms HlsLean.EdgeExtraction.ShellLaw.Y
#print axioms HlsLean.EdgeExtraction.ShellLaw.vector
#print axioms HlsLean.EdgeExtraction.ShellLaw.root
#print axioms HlsLean.EdgeExtraction.ShellLaw.action
#print axioms HlsLean.EdgeExtraction.ShellLaw.center
#print axioms HlsLean.EdgeExtraction.ShellLaw.finite
#print axioms HlsLean.EdgeExtraction.radial_translate
#print axioms HlsLean.EdgeExtraction.helly
#print axioms HlsLean.EdgeExtraction.power_limit
#print axioms HlsLean.EdgeExtraction.reverse_split
#print axioms HlsLean.EdgeExtraction.Control
#print axioms HlsLean.EdgeExtraction.Control.limit
#print axioms HlsLean.EdgeExtraction.Control.potential
#print axioms HlsLean.EdgeExtraction.Control.far
#print axioms HlsLean.EdgeExtraction.continuous_prim
#print axioms HlsLean.EdgeExtraction.Control.continuous
#print axioms HlsLean.EdgeExtraction.Control.mass
#print axioms HlsLean.EdgeExtraction.origin_subtraction
#print axioms HlsLean.EdgeExtraction.prim_cost
#print axioms HlsLean.EdgeExtraction.normalized_cost
#print axioms HlsLean.EdgeExtraction.log_limit
#print axioms HlsLean.EdgeExtraction.shape
#print axioms HlsLean.EdgeExtraction.shape_le
#print axioms HlsLean.EdgeExtraction.shape_integrable
#print axioms HlsLean.EdgeExtraction.shape_tail
#print axioms HlsLean.EdgeExtraction.kernel_bounds
#print axioms HlsLean.EdgeExtraction.potential_bounds
#print axioms HlsLean.EdgeExtraction.Shells
#print axioms HlsLean.EdgeExtraction.Shells.R
#print axioms HlsLean.EdgeExtraction.Shells.S
#print axioms HlsLean.EdgeExtraction.Shells.Z
#print axioms HlsLean.EdgeExtraction.Shells.A
#print axioms HlsLean.EdgeExtraction.Shells.b
#print axioms HlsLean.EdgeExtraction.Shells.Tail
#print axioms HlsLean.EdgeExtraction.Shells.pn
#print axioms HlsLean.EdgeExtraction.Shells.pl
#print axioms HlsLean.EdgeExtraction.Shells.err
#print axioms HlsLean.EdgeExtraction.Shells.pr
#print axioms HlsLean.EdgeExtraction.Shells.mr
#print axioms HlsLean.EdgeExtraction.Shells.ms
#print axioms HlsLean.EdgeExtraction.Shells.Tail.bound
#print axioms HlsLean.EdgeExtraction.Shells.Tail.int
#print axioms HlsLean.EdgeExtraction.Shells.Tail.potential
#print axioms HlsLean.EdgeExtraction.Shells.Tail.scaled
#print axioms HlsLean.EdgeExtraction.Shells.Tail.origin
#print axioms HlsLean.EdgeExtraction.Shells.Selection
#print axioms HlsLean.EdgeExtraction.Shells.select
#print axioms HlsLean.EdgeExtraction.Shells.Selection.W
#print axioms HlsLean.EdgeExtraction.Shells.Selection.ρ
#print axioms HlsLean.EdgeExtraction.Shells.Selection.B
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Φ
#print axioms HlsLean.EdgeExtraction.Shells.Selection.ctrl
#print axioms HlsLean.EdgeExtraction.Shells.Selection.contB
#print axioms HlsLean.EdgeExtraction.Shells.Selection.limB
#print axioms HlsLean.EdgeExtraction.Shells.Selection.limS
#print axioms HlsLean.EdgeExtraction.Shells.Selection.mass
#print axioms HlsLean.EdgeExtraction.Shells.Selection.identify
#print axioms HlsLean.EdgeExtraction.Shells.Selection.pos
#print axioms HlsLean.EdgeExtraction.Shells.Selection.posR
#print axioms HlsLean.EdgeExtraction.Shells.Selection.cont
#print axioms HlsLean.EdgeExtraction.Shells.Laws
#print axioms HlsLean.EdgeExtraction.Shells.Tail.posB
#print axioms HlsLean.EdgeExtraction.Shells.ma
#print axioms HlsLean.EdgeExtraction.Shells.mb'
#print axioms HlsLean.EdgeExtraction.Shells.law
#print axioms HlsLean.EdgeExtraction.Shells.Selection.core
#print axioms HlsLean.EdgeExtraction.Shells.Selection.posB
#print axioms HlsLean.EdgeExtraction.Shells.Selection.limA
#print axioms HlsLean.EdgeExtraction.Shells.Selection.limb
#print axioms HlsLean.EdgeExtraction.Shells.Selection.row_bound
#print axioms HlsLean.EdgeExtraction.Shells.Selection.col_bound
#print axioms HlsLean.EdgeExtraction.Shells.Selection.μ
#print axioms HlsLean.EdgeExtraction.Shells.Selection.η
#print axioms HlsLean.EdgeExtraction.Shells.Selection.V
#print axioms HlsLean.EdgeExtraction.Shells.Selection.prob
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vpos
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vmeas
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vlog
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vscale
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vbound
#print axioms HlsLean.EdgeExtraction.Shells.Selection.sphere_series
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Vpotential
#print axioms HlsLean.EdgeExtraction.Shells.Selection.A₀
#print axioms HlsLean.EdgeExtraction.Shells.Selection.b₀
#print axioms HlsLean.EdgeExtraction.Shells.Selection.μeq
#print axioms HlsLean.EdgeExtraction.Shells.Selection.ηeq
#print axioms HlsLean.EdgeExtraction.Shells.Selection.X
#print axioms HlsLean.EdgeExtraction.Shells.Selection.Y
#print axioms HlsLean.EdgeExtraction.Shells.Selection.u
#print axioms HlsLean.EdgeExtraction.Shells.Selection.root
#print axioms HlsLean.EdgeExtraction.Shells.Selection.nz
#print axioms HlsLean.EdgeExtraction.Shells.Selection.scale
#print axioms HlsLean.EdgeExtraction.Shells.Selection.family
#print axioms HlsLean.EdgeExtraction.Shells.Selection.output
#print axioms HlsLean.EdgeExtraction.Shells.Selection.input
#print axioms HlsLean.EdgeExtraction.Shells.Selection.finite
#print axioms HlsLean.EdgeExtraction.Shells.Selection.edge
#print axioms HlsLean.EdgeExtraction.extract
#print axioms HlsLean.EdgeExtraction.Shells.Selection.derivative
#print axioms HlsLean.EdgeExtraction.Shells.prefix_deriv
#print axioms HlsLean.EdgeExtraction.Shells.suffix_deriv
#print axioms HlsLean.EdgeExtraction.Shells.M
#print axioms HlsLean.EdgeExtraction.Shells.H
#print axioms HlsLean.EdgeExtraction.Shells.D
#print axioms HlsLean.EdgeExtraction.Shells.Cut
#print axioms HlsLean.EdgeExtraction.Shells.intM
#print axioms HlsLean.EdgeExtraction.Shells.Mpos
#print axioms HlsLean.EdgeExtraction.Shells.Mmono
#print axioms HlsLean.EdgeExtraction.Shells.mode_ratio
#print axioms HlsLean.EdgeExtraction.Shells.MD
#print axioms HlsLean.EdgeExtraction.Shells.Dpos
#print axioms HlsLean.EdgeExtraction.Shells.intS
#print axioms HlsLean.EdgeExtraction.Shells.Cut.spos
#print axioms HlsLean.EdgeExtraction.Shells.Cut.hpos
#print axioms HlsLean.EdgeExtraction.Shells.Cut.Hanti
#print axioms HlsLean.EdgeExtraction.Shells.Cut.normH
#print axioms HlsLean.EdgeExtraction.Shells.Cut.first
#print axioms HlsLean.EdgeExtraction.Shells.Cut.mder
#print axioms HlsLean.EdgeExtraction.Shells.Cut.hder
#print axioms HlsLean.EdgeExtraction.Shells.Cut.dder
#print axioms HlsLean.EdgeExtraction.Shells.Cut.Dmono
#print axioms HlsLean.EdgeExtraction.Shells.Cut.weighted
#print axioms HlsLean.EdgeExtraction.Shells.Cut.compare
#print axioms HlsLean.EdgeExtraction.Shells.Cut.delayed
#print axioms HlsLean.EdgeExtraction.Shells.Cut.ratio
#print axioms HlsLean.EdgeExtraction.Shells.Cut.suffix_lower
#print axioms HlsLean.EdgeExtraction.Shells.Cut.log_upper
#print axioms HlsLean.EdgeExtraction.Shells.Cut.compareS
#print axioms HlsLean.EdgeExtraction.Shells.Cut.near_H
#print axioms HlsLean.EdgeExtraction.Shells.Cut.left_D
#print axioms HlsLean.EdgeExtraction.Shells.Cut.left_S
#print axioms HlsLean.EdgeExtraction.Shells.Cut.core
#print axioms HlsLean.EdgeExtraction.Shells.Cut.scalar
#print axioms HlsLean.EdgeExtraction.Shells.Cut.integrated
#print axioms HlsLean.EdgeExtraction.Shells.Cut.envelope
#print axioms HlsLean.EdgeExtraction.Shells.subseq
#print axioms HlsLean.EdgeExtraction.Shells.u
#print axioms HlsLean.EdgeExtraction.Shells.v
#print axioms HlsLean.EdgeExtraction.Shells.Regular
#print axioms HlsLean.EdgeExtraction.Shells.tilt
#print axioms HlsLean.EdgeExtraction.Shells.left_row
#print axioms HlsLean.EdgeExtraction.Shells.right_row
#print axioms HlsLean.EdgeExtraction.Shells.Regular.cut
#print axioms HlsLean.EdgeExtraction.extraction
#print axioms HlsLean.EdgeExtraction.Patch
#print axioms HlsLean.EdgeExtraction.Patch.interior
#print axioms HlsLean.EdgeExtraction.uniform_gap_of_shells
#print axioms HlsLean.EdgeExtraction.Bins
#print axioms HlsLean.EdgeExtraction.quantiles
#print axioms HlsLean.EdgeExtraction.binVec
#print axioms HlsLean.EdgeExtraction.bin_apply
#print axioms HlsLean.EdgeExtraction.bin_sum
#print axioms HlsLean.EdgeExtraction.bin_gram
#print axioms HlsLean.EdgeExtraction.equal_mass
#print axioms HlsLean.EdgeExtraction.side
#print axioms HlsLean.EdgeExtraction.side_apply
#print axioms HlsLean.EdgeExtraction.passage_inner
#print axioms HlsLean.EdgeExtraction.passage_cut
#print axioms HlsLean.EdgeExtraction.bin_nonneg
#print axioms HlsLean.EdgeExtraction.physical_prediction
#print axioms HlsLean.EdgeExtraction.directions
#print axioms HlsLean.EdgeExtraction.schur_lag
#print axioms HlsLean.EdgeExtraction.choose_height
#print axioms HlsLean.EdgeExtraction.cost_kernel
#print axioms HlsLean.EdgeExtraction.truncation
#print axioms HlsLean.EdgeExtraction.transpose_ground
#print axioms HlsLean.EdgeExtraction.weight
#print axioms HlsLean.EdgeExtraction.gramRoot
#print axioms HlsLean.EdgeExtraction.adjKernel
#print axioms HlsLean.EdgeExtraction.Joint
#print axioms HlsLean.EdgeExtraction.gram_mem
#print axioms HlsLean.EdgeExtraction.weights
#print axioms HlsLean.EdgeExtraction.Joint.rootX
#print axioms HlsLean.EdgeExtraction.Joint.rootY
#print axioms HlsLean.EdgeExtraction.Joint.S
#print axioms HlsLean.EdgeExtraction.Joint.xae
#print axioms HlsLean.EdgeExtraction.Joint.yae
#print axioms HlsLean.EdgeExtraction.Joint.energy
#print axioms HlsLean.EdgeExtraction.Joint.positive
#print axioms HlsLean.EdgeExtraction.Joint.measK
#print axioms HlsLean.EdgeExtraction.Joint.pk
#print axioms HlsLean.EdgeExtraction.Joint.ground
#print axioms HlsLean.EdgeExtraction.Joint.prediction
#print axioms HlsLean.EdgeExtraction.past_int
#print axioms HlsLean.EdgeExtraction.past_exp
#print axioms HlsLean.EdgeExtraction.mode_lower
#print axioms HlsLean.EdgeExtraction.lag_nonneg
#print axioms HlsLean.EdgeExtraction.row_lower
#print axioms HlsLean.EdgeExtraction.Strip
#print axioms HlsLean.EdgeExtraction.Sol
#print axioms HlsLean.EdgeExtraction.cap
#print axioms HlsLean.EdgeExtraction.Strip.coeff
#print axioms HlsLean.EdgeExtraction.Strip.cap_pos
#print axioms HlsLean.EdgeExtraction.Strip.maxima
#print axioms HlsLean.EdgeExtraction.Strip.valley
#print axioms HlsLean.EdgeExtraction.rate
#print axioms HlsLean.EdgeExtraction.lag_neg
#print axioms HlsLean.EdgeExtraction.lag_tilt
#print axioms HlsLean.EdgeExtraction.lag_int
#print axioms HlsLean.EdgeExtraction.lag_moment
#print axioms HlsLean.EdgeExtraction.energy_int
#print axioms HlsLean.EdgeExtraction.lag
#print axioms HlsLean.EdgeExtraction.Strip.joint
#print axioms HlsLean.EdgeExtraction.factor
#print axioms HlsLean.EdgeExtraction.factor_pos
#print axioms HlsLean.EdgeExtraction.Strip.translated
#print axioms HlsLean.EdgeExtraction.κ
#print axioms HlsLean.EdgeExtraction.θ
#print axioms HlsLean.EdgeExtraction.multiplier
#print axioms HlsLean.EdgeExtraction.major
#print axioms HlsLean.EdgeExtraction.Strip.kpos
#print axioms HlsLean.EdgeExtraction.Strip.majorant
#print axioms HlsLean.EdgeExtraction.split_weights
#print axioms HlsLean.EdgeExtraction.Strip.bound
#print axioms HlsLean.EdgeExtraction.Index
#print axioms HlsLean.EdgeExtraction.Index.unique
#print axioms HlsLean.EdgeExtraction.Index.exists_of_cost
#print axioms HlsLean.EdgeExtraction.Joint.index_pos
#print axioms HlsLean.EdgeExtraction.Level
#print axioms HlsLean.EdgeExtraction.Cost
#print axioms HlsLean.EdgeExtraction.Strip.level_nn
#print axioms HlsLean.EdgeExtraction.Strip.cost_nn
#print axioms HlsLean.EdgeExtraction.Strip.cut
#print axioms HlsLean.EdgeExtraction.Strip.operator
#print axioms HlsLean.EdgeExtraction.Strip.uniform_cost
#print axioms HlsLean.EdgeExtraction.Strip.index_energy
#print axioms HlsLean.EdgeExtraction.bounded_index_compactness
#print axioms HlsLean.EdgeExtraction.sublinear_strip
#print axioms HlsLean.EdgeExtraction.conv_origin
#print axioms HlsLean.EdgeExtraction.rescale
#print axioms HlsLean.EdgeExtraction.rescaled_profile
#print axioms HlsLean.EdgeExtraction.rescale_row
#print axioms HlsLean.EdgeExtraction.Cylinder
#print axioms HlsLean.EdgeExtraction.Cylinder.ε
#print axioms HlsLean.EdgeExtraction.Cylinder.c
#print axioms HlsLean.EdgeExtraction.Cylinder.shift
#print axioms HlsLean.EdgeExtraction.Cylinder.x
#print axioms HlsLean.EdgeExtraction.Cylinder.y
#print axioms HlsLean.EdgeExtraction.Cylinder.w
#print axioms HlsLean.EdgeExtraction.Cylinder.B
#print axioms HlsLean.EdgeExtraction.Cylinder.S
#print axioms HlsLean.EdgeExtraction.Cylinder.p
#print axioms HlsLean.EdgeExtraction.Cylinder.q
#print axioms HlsLean.EdgeExtraction.Cylinder.relation
#print axioms HlsLean.EdgeExtraction.Cylinder.pq
#print axioms HlsLean.EdgeExtraction.Cylinder.pe
#print axioms HlsLean.EdgeExtraction.Cylinder.pc
#print axioms HlsLean.EdgeExtraction.Cylinder.hx
#print axioms HlsLean.EdgeExtraction.Cylinder.hy
#print axioms HlsLean.EdgeExtraction.Cylinder.scale
#print axioms HlsLean.EdgeExtraction.Cylinder.left
#print axioms HlsLean.EdgeExtraction.Cylinder.right
#print axioms HlsLean.EdgeExtraction.Cylinder.pw
#print axioms HlsLean.EdgeExtraction.Cylinder.pB
#print axioms HlsLean.EdgeExtraction.Cylinder.original
#print axioms HlsLean.EdgeExtraction.Cylinder.unit
#print axioms HlsLean.EdgeExtraction.Cylinder.anti
#print axioms HlsLean.EdgeExtraction.Cylinder.upper
#print axioms HlsLean.EdgeExtraction.Cylinder.se
#print axioms HlsLean.EdgeExtraction.Cylinder.re
#print axioms HlsLean.EdgeExtraction.Cylinder.equation
#print axioms HlsLean.EdgeExtraction.Cylinder.potential
#print axioms HlsLean.EdgeExtraction.Cylinder.bound
#print axioms HlsLean.EdgeExtraction.Cylinder.normalized
#print axioms HlsLean.EdgeExtraction.Cylinder.endpoint
#print axioms HlsLean.EdgeExtraction.Cylinder.critical
#print axioms HlsLean.EdgeExtraction.Cylinder.small_a
#print axioms HlsLean.EdgeExtraction.Cylinder.limit_q
#print axioms HlsLean.EdgeExtraction.Cylinder.small_eps
#print axioms HlsLean.EdgeExtraction.Cylinder.scale_limit
#print axioms HlsLean.EdgeExtraction.Cylinder.shells
#print axioms HlsLean.EdgeExtraction.Cylinder.regular
#print axioms HlsLean.EdgeExtraction.Cylinder.system
#print axioms HlsLean.EdgeExtraction.Cylinder.m
#print axioms HlsLean.EdgeExtraction.Cylinder.mpos
#print axioms HlsLean.EdgeExtraction.Cylinder.msq
#print axioms HlsLean.EdgeExtraction.Cylinder.msq'
#print axioms HlsLean.EdgeExtraction.Cylinder.left_square
#print axioms HlsLean.EdgeExtraction.Cylinder.right_square
#print axioms HlsLean.EdgeExtraction.Cylinder.product
#print axioms HlsLean.EdgeExtraction.Cylinder.kernel
#print axioms HlsLean.EdgeExtraction.marginal
#print axioms HlsLean.EdgeExtraction.Cylinder.laws
#print axioms HlsLean.EdgeExtraction.profile_of_regular
#print axioms HlsLean.EdgeExtraction.Cylinder.edge
#print axioms HlsLean.EdgeExtraction.Cylinder.edge_of_variation
#print axioms HlsLean.EdgeExtraction.Oriented
#print axioms HlsLean.EdgeExtraction.Oriented.edge
#print axioms HlsLean.EdgeExtraction.uniform_radial_gap_of_cylinders
#print axioms HlsLean.EdgeExtraction.Angular.Equation
#print axioms HlsLean.EdgeExtraction.Angular.constant
#print axioms HlsLean.EdgeExtraction.Angular.Equation.unique
#print axioms HlsLean.EdgeExtraction.Angular.recurrence
#print axioms HlsLean.EdgeExtraction.Angular.major_sum
#print axioms HlsLean.EdgeExtraction.Angular.differentiated
#print axioms HlsLean.EdgeExtraction.Angular.val
#print axioms HlsLean.EdgeExtraction.Angular.vel
#print axioms HlsLean.EdgeExtraction.Angular.acc
#print axioms HlsLean.EdgeExtraction.Angular.series
#print axioms HlsLean.EdgeExtraction.Angular.slope
#print axioms HlsLean.EdgeExtraction.Angular.series_sum
#print axioms HlsLean.EdgeExtraction.Angular.series_diff
#print axioms HlsLean.EdgeExtraction.Angular.flux_term
#print axioms HlsLean.EdgeExtraction.Angular.series_equation
#print axioms HlsLean.EdgeExtraction.Angular.B
#print axioms HlsLean.EdgeExtraction.Angular.J
#print axioms HlsLean.EdgeExtraction.Angular.C
#print axioms HlsLean.EdgeExtraction.Angular.flux
#print axioms HlsLean.EdgeExtraction.Angular.angle_diff
#print axioms HlsLean.EdgeExtraction.Angular.shell_cont
#print axioms HlsLean.EdgeExtraction.Angular.sc
#print axioms HlsLean.EdgeExtraction.Angular.sd
#print axioms HlsLean.EdgeExtraction.Angular.jd
#print axioms HlsLean.EdgeExtraction.Angular.md
#print axioms HlsLean.EdgeExtraction.Angular.divergence
#print axioms HlsLean.EdgeExtraction.Angular.flux_deriv
#print axioms HlsLean.EdgeExtraction.Angular.chord_relation
#print axioms HlsLean.EdgeExtraction.Angular.angle_zero
#print axioms HlsLean.EdgeExtraction.Angular.mean
#print axioms HlsLean.EdgeExtraction.Angular.speed
#print axioms HlsLean.EdgeExtraction.Angular.mean_equation
#print axioms HlsLean.EdgeExtraction.Angular.polar_series
#print axioms HlsLean.EdgeExtraction.Angular.raySpeed
#print axioms HlsLean.EdgeExtraction.Angular.ray_equation
#print axioms HlsLean.EdgeExtraction.Angular.rays_series
#print axioms HlsLean.EdgeExtraction.surface_factor
#print axioms HlsLean.EdgeExtraction.angular_mass
#print axioms HlsLean.EdgeExtraction.spherical_series
#print axioms HlsLean.EdgeExtraction.SphereParams
#print axioms HlsLean.EdgeExtraction.RadialRows
#print axioms HlsLean.EdgeExtraction.decrease_of_unroll
#print axioms HlsLean.EdgeExtraction.rows_of_fiber
#print axioms HlsLean.EdgeExtraction.SphereParams.dim
#print axioms HlsLean.EdgeExtraction.SphereParams.hw
#print axioms HlsLean.EdgeExtraction.SphereParams.product
#print axioms HlsLean.EdgeExtraction.SphereParams.series
#print axioms HlsLean.EdgeExtraction.SphereParams.kernels
#print axioms HlsLean.EdgeExtraction.SphereParams.cutoff
#print axioms HlsLean.EdgeExtraction.SphereParams.lift
#print axioms HlsLean.EdgeExtraction.SphereParams.regular
#print axioms HlsLean.EdgeExtraction.SphereParams.solution
#print axioms HlsLean.EdgeExtraction.SphereParams.origin
#print axioms HlsLean.EdgeExtraction.SphereParams.vmax
#print axioms HlsLean.EdgeExtraction.SphereParams.cylinder
#print axioms HlsLean.EdgeExtraction.SphereParams.law
#print axioms HlsLean.EdgeExtraction.SphereParams.dilation
#print axioms HlsLean.EdgeExtraction.SphereParams.morse
#print axioms HlsLean.EdgeExtraction.dual
#print axioms HlsLean.EdgeExtraction.SphereParams.dual_params
#print axioms HlsLean.EdgeExtraction.RadialRows.dual_rows
#print axioms HlsLean.EdgeExtraction.transpose
#print axioms HlsLean.EdgeExtraction.transpose_law
#print axioms HlsLean.EdgeExtraction.transpose_second
#print axioms HlsLean.EdgeExtraction.transpose_third
#print axioms HlsLean.EdgeExtraction.physicalSystem
#print axioms HlsLean.EdgeExtraction.physical_params
#print axioms HlsLean.EdgeExtraction.Maximal
#print axioms HlsLean.EdgeExtraction.variation_of_maximal
#print axioms HlsLean.EdgeExtraction.Point
#print axioms HlsLean.EdgeExtraction.Point.of_maximal
#print axioms HlsLean.EdgeExtraction.Point.value
#print axioms HlsLean.EdgeExtraction.Point.gap
#print axioms HlsLean.EdgeExtraction.Point.swap
#print axioms HlsLean.EdgeExtraction.Point.swap_value
#print axioms HlsLean.EdgeExtraction.Point.edgeP
#print axioms HlsLean.EdgeExtraction.Point.edgeQ
#print axioms HlsLean.EdgeExtraction.Point.orient
#print axioms HlsLean.EdgeExtraction.Point.orient_value
#print axioms HlsLean.EdgeExtraction.Point.orient_exponent
#print axioms HlsLean.EdgeExtraction.Point.edge
#print axioms HlsLean.EdgeExtraction.Point.uniform_near_edges
#print axioms HlsLean.EdgeExtraction.Point.uniform_branch
#print axioms HlsLean.EdgeExtraction.Arc
#print axioms HlsLean.EdgeExtraction.Arc.values
#print axioms HlsLean.EdgeExtraction.Arc.bound
#print axioms HlsLean.EdgeExtraction.Arc.of_path
#print axioms HlsLean.EdgeExtraction.uniform_radial_gap_of_arcs
#print axioms HlsLean.EdgeExtraction.between_hits
#print axioms HlsLean.EdgeExtraction.decay_on
#print axioms HlsLean.EdgeExtraction.growth_on
#print axioms HlsLean.EdgeExtraction.pass_left
#print axioms HlsLean.EdgeExtraction.Crossing
#print axioms HlsLean.EdgeExtraction.Strip.travel
#print axioms HlsLean.EdgeExtraction.Crossing.floor
#print axioms HlsLean.EdgeExtraction.Crossing.smaller
#print axioms HlsLean.EdgeExtraction.Crossing.span
#print axioms HlsLean.EdgeExtraction.impossible_tail
#print axioms HlsLean.EdgeExtraction.Crossing.tails
#print axioms HlsLean.EdgeExtraction.Strip.uniform_tails
#print axioms HlsLean.EdgeExtraction.Sol.shift
#print axioms HlsLean.EdgeExtraction.Sol.fields
#print axioms HlsLean.EdgeExtraction.sup_conv
#print axioms HlsLean.EdgeExtraction.row_modulus
#print axioms HlsLean.EdgeExtraction.Strip.capV
#print axioms HlsLean.EdgeExtraction.Strip.lagL
#print axioms HlsLean.EdgeExtraction.Strip.hit
#print axioms HlsLean.EdgeExtraction.Strip.vanishing
#print axioms HlsLean.EdgeExtraction.Strip.modulus
#print axioms HlsLean.EdgeExtraction.zero_norm
#print axioms HlsLean.EdgeExtraction.Strip.precompact
#print axioms HlsLean.EdgeExtraction.limit_conv_eq
#print axioms HlsLean.EdgeExtraction.reduced
#print axioms HlsLean.EdgeExtraction.Strip.limit_rows
#print axioms HlsLean.EdgeExtraction.shiftIso
#print axioms HlsLean.EdgeExtraction.translated_rep
#print axioms HlsLean.EdgeExtraction.shifted_singular
#print axioms HlsLean.EdgeExtraction.finite_index_of_le
#print axioms HlsLean.EdgeExtraction.index_limit
#print axioms HlsLean.EdgeExtraction.exp_row
#print axioms HlsLean.EdgeExtraction.expEnvelope
#print axioms HlsLean.EdgeExtraction.Strip.localized
#print axioms HlsLean.EdgeExtraction.linearized
#print axioms HlsLean.EdgeExtraction.Strip.dominate
#print axioms HlsLean.EdgeExtraction.Strip.strong
#print axioms HlsLean.EdgeExtraction.Strip.bounded_index_compactness
#print axioms HlsLean.EdgeExtraction.SphereParams.strip
#print axioms HlsLean.EdgeExtraction.SphereParams.threshold
#print axioms HlsLean.EdgeExtraction.marginal_mass
#print axioms HlsLean.EdgeExtraction.data_congr
#print axioms HlsLean.EdgeExtraction.same_spectrum
#print axioms HlsLean.EdgeExtraction.terminal
#print axioms HlsLean.EdgeExtraction.terminal_a
#print axioms HlsLean.EdgeExtraction.same_exponents
#print axioms HlsLean.EdgeExtraction.Interior
#print axioms HlsLean.EdgeExtraction.Interior.arc
#print axioms HlsLean.EdgeExtraction.Interior.mem
#print axioms HlsLean.EdgeExtraction.Interior.covers
#print axioms HlsLean.EdgeExtraction.middle
#print axioms HlsLean.EdgeExtraction.branch
#print axioms HlsLean.EdgeExtraction.uniform_radial_gap_of_segments
#print axioms HlsLean.EdgeExtraction.Euclidean.area
#print axioms HlsLean.EdgeExtraction.Euclidean.ae_log
#print axioms HlsLean.EdgeExtraction.Euclidean.density
#print axioms HlsLean.EdgeExtraction.Euclidean.lift
#print axioms HlsLean.EdgeExtraction.Euclidean.pair
#print axioms HlsLean.EdgeExtraction.Euclidean.density_pos
#print axioms HlsLean.EdgeExtraction.Euclidean.Test
#print axioms HlsLean.EdgeExtraction.Euclidean.unit
#print axioms HlsLean.EdgeExtraction.Euclidean.clip
#print axioms HlsLean.EdgeExtraction.Euclidean.Test.mem
#print axioms HlsLean.EdgeExtraction.Euclidean.Test.marginal
#print axioms HlsLean.EdgeExtraction.Euclidean.Test.physical
#print axioms HlsLean.EdgeExtraction.Euclidean.Test.norm
#print axioms HlsLean.EdgeExtraction.Euclidean.potential
#print axioms HlsLean.EdgeExtraction.Euclidean.radial
#print axioms HlsLean.EdgeExtraction.Euclidean.potential_int
#print axioms HlsLean.EdgeExtraction.Euclidean.weighted_row
#print axioms HlsLean.EdgeExtraction.Euclidean.pairing
#print axioms HlsLean.EdgeExtraction.Euclidean.index_p
#print axioms HlsLean.EdgeExtraction.Euclidean.maximal
#print axioms HlsLean.EdgeExtraction.Euclidean.variation
#print axioms HlsLean.EdgeExtraction.Extremizer
#print axioms HlsLean.EdgeExtraction.Extremizer.point
#print axioms HlsLean.EdgeExtraction.Extremizer.value
#print axioms HlsLean.EdgeExtraction.Extremizer.mem
#print axioms HlsLean.EdgeExtraction.Extremizer.divergent
#print axioms HlsLean.EdgeExtraction.Extremizer.edge_of_extremizers
#print axioms HlsLean.EdgeExtraction.Extremizer.uniform_of_segments
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.TwoSides
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.residual_sides
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.TwoSides.translate
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.TwoSides.cut
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.cost
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.TwoSides.smooth
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.TwoSides.modulus
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.primitive
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.smooth_conv
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.transfer
#print axioms HlsLean.EdgeExtraction.EdgeRegularity.regular
#print axioms HlsLean.EdgeExtraction.Shells.Selection.smooth
#print axioms HlsLean.EdgeExtraction.Shells.Selection.balance
#print axioms HlsLean.EdgeExtraction.decreasing
#print axioms HlsLean.EdgeExtraction.interior
#print axioms HlsLean.EdgeExtraction.uniform_radial_gap_unconditional
#print axioms HlsLean.EdgeExtraction.uniform_extremizer_gap
#print axioms HlsLean.EdgeExtraction.Physical
#print axioms HlsLean.EdgeExtraction.Physical.extremizer
#print axioms HlsLean.EdgeExtraction.Physical.scaled
#print axioms HlsLean.EdgeExtraction.Physical.extract
#print axioms HlsLean.EdgeExtraction.Physical.uniform
#print axioms HlsLean.EdgeExtraction.Identified
#print axioms HlsLean.EdgeExtraction.identified_extraction
#print axioms HlsLean.EdgeExtraction.Point.identifiedP
#print axioms HlsLean.EdgeExtraction.Physical.identified
#print axioms HlsLean.EdgeExtraction.unrolled_power
#print axioms HlsLean.EdgeExtraction.Physical.of_optimizer
#print axioms HlsLean.EdgeExtraction.sublinear_data
#print axioms HlsLean.EdgeExtraction.index_energy_of_fiber
#print axioms HlsLean.EdgeExtraction.halves
#print axioms HlsLean.EdgeExtraction.median_control
#print axioms HlsLean.EdgeExtraction.Strip.median_hit
#print axioms HlsLean.EdgeExtraction.Strip.median_limit
#print axioms HlsLean.EdgeExtraction.SphereParams.fiber_of_limit
#print axioms HlsLean.EdgeExtraction.compact_energy_of_fiber
#print axioms HlsLean.EdgeExtraction.bounded_index_of_fiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.support_pos_of_unit_rpow
#print axioms HlsLean.EdgeExtraction.SegmentProof.extremal_pairing_eq_sharpConst
#print axioms HlsLean.EdgeExtraction.SegmentProof.extremal_to_solves_unconditional
#print axioms HlsLean.EdgeExtraction.SegmentProof.integral_radial_log
#print axioms HlsLean.EdgeExtraction.SegmentProof.shiftC0
#print axioms HlsLean.EdgeExtraction.SegmentProof.shiftC0_apply
#print axioms HlsLean.EdgeExtraction.SegmentProof.exists_shift_mem_fiber
#print axioms HlsLean.EdgeExtraction.SegmentProof.physicalPairOfFields_shift
#print axioms HlsLean.EdgeExtraction.SegmentProof.physicalPairOfFields_nonneg
#print axioms HlsLean.EdgeExtraction.SegmentProof.optimizerOfFields_props
#print axioms HlsLean.EdgeExtraction.SegmentProof.optimizerOfFields_extremal_and_orbit_of_solves_orbit
#print axioms HlsLean.EdgeExtraction.SegmentProof.center_solves_to_fiber
#print axioms HlsLean.EdgeExtraction.normalize_extremal
#print axioms HlsLean.EdgeExtraction.extract_of_extremal
#print axioms HlsLean.EdgeExtraction.uniform_gap_of_extremal
