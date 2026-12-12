import HlsLean.GlobalUniqueness
import HlsLean.Foundations.HLSBound
import HlsLean.Foundations.RieszRearrangement
import Scout1.Track1Ready
import Scout2.LiebExistence
import Scout2.ConcentrationCompactness
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lieb (1983) Existence of Extremizers for Critical HLS and Doubly-Weighted Stein–Weiss

First-principles Lean 4 / Mathlib4 formalization of Lieb (1983) Theorems 2.3 and 5.1,
discharging `HlsLean.Global.Path.attained` with zero `sorry`, zero custom axioms
(`{propext, Classical.choice, Quot.sound}`), and zero duplication across the 10-track
foundations suite.

## Architecture
1. **Exponents, Stein–Weiss Bridge & Rearrangement Reduction:** Directly consumes
   `HlsLean.Foundations.HLSBound` (`e.steinWeiss`, `e.steinWeiss_swap`, `e.pairing_le`,
   `e.sharp_bounds`, `e.sharp_toReal`, `SteinWeiss.integrable_product`, `SteinWeiss.adjoint`)
   and `HlsLean.Foundations.RieszRearrangement` (`steinWeiss_rearrangement`, `realStar`,
   `realStar_order`, `unitPair_star`) to obtain a nonnegative, radially nonincreasing
   maximizing sequence for `sharpConst e = e.sharp.toReal`.
2. **Critical Scaling Invariance & Median Pinning:** Using Haar scaling
   (`Measure.integral_comp_smul_of_nonneg`) and the Intermediate Value Theorem, every
   radial maximizing pair is dilated so that `∫ x in closedBall 0 1, |f x| ^ e.p = 1 / 2`.
3. **Radial Envelope, Helly Selection & Non-Vanishing:** Using `Scout2.LiebExistence`
   (`HlsScout.radial_pow_mul_ball_le`, `HlsScout.radial_selection_pair`) and
   `Scout1.Track1Ready` (`PDEResLib.lintegral_ball_norm_rpow`, `lintegral_compl_ball_norm_rpow`),
   we extract a pointwise convergent subsequence on `Space n \ {0}` and rule out vanishing
   via separated radial tail bounds and the strict split factor `2^(1 - 1/p - 1/r) < 1`.
4. **Brezis–Lieb, Weak Cross-Term Vanishing, Strict Two-Component Hölder & Attainment:**
   Using `D5.S3.Topology.Measures.BrezisLiebPowerDefect.brezis_lieb_power_defect` and
   `IntegralEpsilonDomination.tendsto_integral_of_epsilon_domination`, we prove strong
   $L^p \times L^r$ convergence (`radial_maximizing_seq_compact`), uniform two-ended
   tail tightness (`radial_maximizing_seq_tight`), Lions compactness
   (`radial_maximizing_seq_lions_compact` via `Scout2.ConcentrationCompactness`),
   existence of radial extremizers for both doubly weighted Stein–Weiss (`exists_extremal`)
   and unweighted HLS (`exists_extremal_hls`), and discharge `HlsLean.Global.Path.attained`
   (`path_attained_of_lift`, `path_attained_of_orbit`).
-/

noncomputable section

open MeasureTheory Set Filter Metric Topology Module
open scoped ENNReal NNReal Pointwise

namespace HlsLean.LiebExistence

open HlsLean HlsLean.Global HlsLean.OddReflection HlsLean.Rearrangement

/-! ## Section 1: Exponents, `HLSBound` bridge, and `RieszRearrangement` radial reduction -/

section SetupAndBridge

variable {n : ℕ} (e : Exponents n)

theorem nat_dim_pos (e : Exponents n) : 0 < n :=
  Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one e.admissible.dim)

theorem dim_pos (e : Exponents n) : (0 : ℝ) < n :=
  lt_of_lt_of_le zero_lt_one e.admissible.dim

lemma finNonempty (e : Exponents n) : Nonempty (Fin n) :=
  ⟨⟨0, nat_dim_pos e⟩⟩

theorem space_nontrivial (e : Exponents n) : Nontrivial (Space n) := by
  have : Nonempty (Fin n) := finNonempty e
  infer_instance

theorem p_gt_one : 1 < e.p := (Riesz.steinWeiss e.admissible).p_gt
theorem r_gt_one : 1 < e.r := (Riesz.steinWeiss e.admissible).r_gt
theorem p_pos : 0 < e.p := zero_lt_one.trans (p_gt_one e)
theorem r_pos : 0 < e.r := zero_lt_one.trans (r_gt_one e)
theorem P_pos : 0 < e.P := (Riesz.steinWeiss e.admissible).P_pos
theorem Q_pos : 0 < e.Q := (Riesz.steinWeiss e.admissible).Q_pos
theorem pConj_pos : 0 < e.P + 1 := by linarith [P_pos e]
theorem rConj_pos : 0 < e.Q + 1 := by linarith [Q_pos e]
theorem A_pos : 0 < e.a - e.β := (Riesz.steinWeiss e.admissible).A_pos
theorem B_pos : 0 < e.b - e.γ := (Riesz.steinWeiss e.admissible).B_pos
theorem lambda_pos : 0 < (n : ℝ) - e.α := sub_pos.mpr e.admissible.subdim
theorem alpha_net_pos : 0 < e.α - e.β - e.γ := by linarith [e.admissible.strict]

theorem holderConjugate_p : e.p.HolderConjugate (e.P + 1) :=
  HlsLean.SteinWeiss.holder (p_gt_one e)

theorem holderConjugate_r : e.r.HolderConjugate (e.Q + 1) :=
  HlsLean.SteinWeiss.holder (r_gt_one e)

theorem inv_p_add_inv_r_gt_one : 1 < 1 / e.p + 1 / e.r := by
  have hn := dim_pos e
  have hstrict := alpha_net_pos e
  have hh := e.admissible.hyperbola
  have h1 : (e.β + e.γ + (n : ℝ) - e.α) / (n : ℝ) = 1 - (e.α - e.β - e.γ) / (n : ℝ) := by
    field_simp; ring
  have h2 : 0 < (e.α - e.β - e.γ) / (n : ℝ) := div_pos hstrict hn
  linarith

theorem pConj_div_r_gt_one : 1 < (e.P + 1) / e.r := by
  have hr : 0 < e.r := r_pos e
  have hpc : 0 < e.P + 1 := pConj_pos e
  have hconj := (holderConjugate_p e).inv_add_inv_eq_one
  have hgt := inv_p_add_inv_r_gt_one e
  rw [one_div, one_div] at hgt
  have hlt : (e.P + 1)⁻¹ < e.r⁻¹ := by linarith
  exact (one_lt_div hr).mpr ((inv_lt_inv₀ hpc hr).mp hlt)

/-- Transpose `(β, p) ↔ (γ, r)` of admissible exponents. -/
def swapExp (e : Exponents n) : Exponents n where
  α := e.α
  β := e.γ
  γ := e.β
  p := e.r
  r := e.p
  admissible := e.admissible.swap

theorem ofReal_p_ne_zero : ENNReal.ofReal e.p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (p_pos e)).ne'
theorem ofReal_r_ne_zero : ENNReal.ofReal e.r ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (r_pos e)).ne'

theorem volume_ball_one_pos (e : Exponents n) : 0 < volume (Metric.ball (0 : Space n) 1) := by
  have := space_nontrivial e
  exact measure_ball_pos volume 0 zero_lt_one

theorem volume_ball_one_lt_top : volume (Metric.ball (0 : Space n) 1) < ⊤ :=
  measure_ball_lt_top

theorem volume_real_ball_one_pos (e : Exponents n) : 0 < volume.real (Metric.ball (0 : Space n) 1) :=
  ENNReal.toReal_pos (volume_ball_one_pos e).ne' volume_ball_one_lt_top.ne

theorem ae_ne_zero (e : Exponents n) : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by
  have := space_nontrivial e
  rw [ae_iff]; simp

theorem ae_prod_ne (e : Exponents n) :
    ∀ᵐ p : Space n × Space n ∂(volume.prod volume), p.1 ≠ p.2 := by
  have := space_nontrivial e
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    (ae_of_all _ fun x => by rw [ae_iff]; simp)

/-- Real sharp Stein–Weiss / HLS constant `C_♯ = e.sharp.toReal`, reusing Track 01 (`HLSBound`). -/
def sharpConst : ℝ := e.sharp.toReal

theorem sharpConst_eq_sSup :
    sharpConst e = sSup {a : ℝ | ∃ z : Pair n, e.unitPair z ∧ a = |e.pairing z|} :=
  e.sharp_toReal

theorem sharpConst_pos : 0 < sharpConst e :=
  ENNReal.toReal_pos e.sharp_pos.ne' e.sharp_lt_top.ne

theorem abs_pairing_le_sharpConst_unit {g : Pair n} (hg : e.unitPair g) :
    |e.pairing g| ≤ sharpConst e := by
  have h := e.unit_le_sharp hg
  rw [Real.enorm_eq_ofReal_abs] at h
  exact (ENNReal.ofReal_le_iff_le_toReal e.sharp_lt_top.ne).mp h

lemma eLpNorm_eq_ofReal_rpow {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal ((∫ x, |f x| ^ p) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hint : Integrable (fun x => |f x| ^ p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have heq : (∫⁻ x, ‖f x‖ₑ ^ p) = ENNReal.ofReal (∫ x, |f x| ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.norm_eq_abs, ofReal_norm]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (by positivity)]

lemma eLpNorm_toReal_eq {p : ℝ} (hp : 0 < p) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ x, |f x| ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_ofReal_rpow hp hf,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)]

/-- Real-valued sharp doubly-weighted Stein–Weiss bilinear inequality, directly from
`HlsLean.Global.Exponents.pairing_le`. -/
theorem abs_pairing_le_sharpConst {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    |e.pairing (f, g)| ≤
      sharpConst e * (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := by
  have h := e.pairing_le hf hg
  have htop : e.sharp * eLpNorm f (ENNReal.ofReal e.p) volume *
      eLpNorm g (ENNReal.ofReal e.r) volume ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top e.sharp_lt_top hf.2) hg.2).ne
  have hreal := ENNReal.toReal_mono htop h
  rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    eLpNorm_toReal_eq (p_pos e) hf, eLpNorm_toReal_eq (r_pos e) hg] at hreal
  exact hreal

lemma admissible_finrank : Riesz.Critical (Module.finrank ℝ (Space n)) e.α e.β e.γ e.p e.r := by
  simpa only [Space, finrank_euclideanSpace_fin] using e.admissible

lemma pairing_integrable_prod {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    Integrable (fun p : Space n × Space n =>
      f p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * g p.2)
      (volume.prod volume) := by
  have h := HlsLean.SteinWeiss.integrable_product (μ := (volume : Measure (Space n)))
    (admissible_finrank e) hf hg
  have hfin : (Module.finrank ℝ (Space n) : ℝ) = (n : ℝ) := by simp [Space]
  refine h.congr (ae_of_all _ fun p => ?_)
  dsimp only [riesz]
  rw [hfin, neg_sub]
  ring

lemma pairing_eq_integral_prod {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    e.pairing (f, g) =
      ∫ p : Space n × Space n,
        f p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * g p.2
      ∂(volume.prod volume) := by
  rw [integral_prod _ (pairing_integrable_prod e hf hg)]
  unfold Exponents.pairing Exponents.potential
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => by ring)

lemma pairing_nonneg {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ y, 0 ≤ g y) :
    0 ≤ e.pairing (f, g) := by
  rw [pairing_eq_integral_prod e hf hg]
  refine integral_nonneg_of_ae ?_
  have h1 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), 0 ≤ f p.1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf0
  have h2 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), 0 ≤ g p.2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg0
  filter_upwards [h1, h2] with p hp1 hp2
  unfold riesz
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp1 (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)) hp2

lemma pairing_adjoint {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    e.pairing (f, g) = ∫ y, g y * e.potential e.γ e.β f y := by
  have ht := HlsLean.SteinWeiss.adjoint (μ := (volume : Measure (Space n)))
    (admissible_finrank e) hf hg
  have hrew : ∀ (β γ : ℝ) (h : Space n → ℝ),
      HlsLean.SteinWeiss.weighted (volume : Measure (Space n)) e.α β γ h = e.potential β γ h := by
    intro β γ h; funext x
    simp [HlsLean.SteinWeiss.weighted, Exponents.potential, riesz, neg_sub, Space]
  simpa only [Exponents.pairing, hrew] using ht

lemma pairing_add_left {f₁ f₂ g : Space n → ℝ}
    (hf₁ : MemLp f₁ (ENNReal.ofReal e.p) volume)
    (hf₂ : MemLp f₂ (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume) :
    e.pairing (fun x => f₁ x + f₂ x, g) = e.pairing (f₁, g) + e.pairing (f₂, g) := by
  unfold Exponents.pairing
  rw [← integral_add (e.pairing_integrable hf₁ hg) (e.pairing_integrable hf₂ hg)]
  refine integral_congr_ae (ae_of_all _ fun x => by ring)

lemma pairing_add_right {f g₁ g₂ : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg₁ : MemLp g₁ (ENNReal.ofReal e.r) volume)
    (hg₂ : MemLp g₂ (ENNReal.ofReal e.r) volume) :
    e.pairing (f, fun y => g₁ y + g₂ y) = e.pairing (f, g₁) + e.pairing (f, g₂) := by
  have hsum : MemLp (fun y => g₁ y + g₂ y) (ENNReal.ofReal e.r) volume := hg₁.add hg₂
  rw [pairing_adjoint e hf hsum, pairing_adjoint e hf hg₁, pairing_adjoint e hf hg₂]
  have h1 : Integrable (fun y => g₁ y * e.potential e.γ e.β f y) volume :=
    (swapExp e).pairing_integrable hg₁ hf
  have h2 : Integrable (fun y => g₂ y * e.potential e.γ e.β f y) volume :=
    (swapExp e).pairing_integrable hg₂ hf
  rw [← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun y => by ring)

/-- For nonnegative `f ∈ L^p, g ∈ L^r`, `ENNReal.ofReal (e.pairing (f, g))` equals the
doubly weighted `lintegral` form matching `HlsLean.Rearrangement.steinWeiss_rearrangement`. -/
lemma ofReal_pairing_eq_lintegral {f g : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume)
    (hg : MemLp g (ENNReal.ofReal e.r) volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hg0 : ∀ᵐ y, 0 ≤ g y) :
    ENNReal.ofReal (e.pairing (f, g)) =
      ∫⁻ x, ∫⁻ y, ‖x - y‖ₑ ^ (-((n : ℝ) - e.α)) * ‖x‖ₑ ^ (-e.β) * ‖y‖ₑ ^ (-e.γ) *
        (‖f x‖ₑ * ‖g y‖ₑ) := by
  have hint := pairing_integrable_prod e hf hg
  have h1 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), 0 ≤ f p.1 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hf0
  have h2 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), 0 ≤ g p.2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hg0
  have hnn : ∀ᵐ p : Space n × Space n ∂(volume.prod volume),
      0 ≤ f p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * g p.2 := by
    filter_upwards [h1, h2] with p hp1 hp2
    unfold riesz
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp1 (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)) hp2
  rw [pairing_eq_integral_prod e hf hg, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hae_good : ∀ᵐ p : Space n × Space n ∂(volume.prod volume),
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
    have hz1 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), p.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_ne_zero e)
    have hz2 : ∀ᵐ p : Space n × Space n ∂(volume.prod volume), p.2 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_ne_zero e)
    filter_upwards [hz1, hz2, ae_prod_ne e] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩
  have hmeas_rhs : AEMeasurable (fun p : Space n × Space n =>
      ‖p.1 - p.2‖ₑ ^ (-((n : ℝ) - e.α)) * ‖p.1‖ₑ ^ (-e.β) * ‖p.2‖ₑ ^ (-e.γ) *
        (‖f p.1‖ₑ * ‖g p.2‖ₑ)) (volume.prod volume) := by
    have hk : Measurable (fun p : Space n × Space n =>
        ‖p.1 - p.2‖ₑ ^ (-((n : ℝ) - e.α)) * ‖p.1‖ₑ ^ (-e.β) * ‖p.2‖ₑ ^ (-e.γ)) := by fun_prop
    exact hk.aemeasurable.mul (hf.1.enorm.comp_fst.mul hg.1.enorm.comp_snd)
  rw [← lintegral_prod _ hmeas_rhs]
  refine lintegral_congr_ae ?_
  filter_upwards [hnn, hae_good] with p hpnn ⟨hp1, hp2, hp3⟩
  have h1p : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
  have h2p : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp3)
  have h3p : 0 < ‖p.2‖ := norm_pos_iff.mpr hp2
  rw [← Real.enorm_eq_ofReal hpnn]
  unfold riesz
  rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg h1p.le _),
    Real.enorm_eq_ofReal (Real.rpow_nonneg h2p.le _),
    Real.enorm_eq_ofReal (Real.rpow_nonneg h3p.le _),
    ← ENNReal.ofReal_rpow_of_pos h1p, ← ENNReal.ofReal_rpow_of_pos h2p,
    ← ENNReal.ofReal_rpow_of_pos h3p, ofReal_norm, ofReal_norm, ofReal_norm]
  ring

/-- Nonnegative radially nonincreasing predicate on `Space n \ {0}` (allowing singular
blowup at the origin when `β > 0` or `γ > 0`). -/
def RadialAntitonePos (f : Space n → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x y, x ≠ 0 → ‖x‖ ≤ ‖y‖ → f y ≤ f x)

/-- Rearranging any unit pair via `HlsLean.Rearrangement.realStar` does not decrease
`|e.pairing z|`, directly consuming Track 02's `steinWeiss_rearrangement`. -/
theorem abs_pairing_le_pairing_realStar {z : Pair n} (hz : e.unitPair z) :
    |e.pairing z| ≤ e.pairing (realStar z.1, realStar z.2) := by
  have : Nonempty (Fin n) := finNonempty e
  have hstar_unit := unitPair_star e hz
  have hnn1 : ∀ x, 0 ≤ realStar z.1 x := fun _ => ENNReal.toReal_nonneg
  have hnn2 : ∀ y, 0 ≤ realStar z.2 y := fun _ => ENNReal.toReal_nonneg
  have hpair_nn : 0 ≤ e.pairing (realStar z.1, realStar z.2) :=
    pairing_nonneg e hstar_unit.1 hstar_unit.2.1 (ae_of_all _ hnn1) (ae_of_all _ hnn2)
  have habs1 : MemLp (fun x => |z.1 x|) (ENNReal.ofReal e.p) volume := hz.1.abs
  have habs2 : MemLp (fun y => |z.2 y|) (ENNReal.ofReal e.r) volume := hz.2.1.abs
  refine (ENNReal.ofReal_le_ofReal_iff hpair_nn).mp ?_
  have h1 : ENNReal.ofReal |e.pairing z| ≤
      ENNReal.ofReal (e.pairing (fun x => |z.1 x|, fun y => |z.2 y|)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pairing_eq_integral_prod e hz.1 hz.2.1, pairing_eq_integral_prod e habs1 habs2]
    calc |∫ p : Space n × Space n,
          z.1 p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * z.2 p.2
          ∂(volume.prod volume)|
        ≤ ∫ p : Space n × Space n,
          |z.1 p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * z.2 p.2|
          ∂(volume.prod volume) := abs_integral_le_integral_abs
      _ = ∫ p : Space n × Space n,
          |z.1 p.1| * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * |z.2 p.2|
          ∂(volume.prod volume) := by
          refine integral_congr_ae (ae_of_all _ fun p => ?_)
          unfold riesz
          simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine h1.trans ?_
  rw [ofReal_pairing_eq_lintegral e habs1 habs2
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _),
    ofReal_pairing_eq_lintegral e hstar_unit.1 hstar_unit.2.1
      (ae_of_all _ hnn1) (ae_of_all _ hnn2)]
  have habs_enorm : ∀ (w : Space n → ℝ) (x : Space n), ‖|w x|‖ₑ = ‖w x‖ₑ := fun w x => by
    simp [Real.enorm_eq_ofReal_abs]
  simp_rw [habs_enorm]
  have hrearr := steinWeiss_rearrangement e.admissible.left e.admissible.right (lambda_pos e).le
    hz.1.1.enorm hz.2.1.1.enorm
  refine hrearr.trans_eq ?_
  have hae1 := realStar_ae (p_pos e) hz.1
  have hae2 := realStar_ae (r_pos e) hz.2.1
  refine lintegral_congr_ae ?_
  filter_upwards [hae1] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [hae2] with y hy
  rw [hx, hy]

/-- **Existence of a radial nonincreasing maximizing sequence** for the unrestricted sharp
constant `sharpConst e`, obtained directly from `HLSBound` and `RieszRearrangement`. -/
theorem exists_radial_maximizing_seq :
    ∃ seq : ℕ → Pair n,
      (∀ k, e.unitPair (seq k)) ∧
      (∀ k, RadialAntitonePos (seq k).1) ∧
      (∀ k, RadialAntitonePos (seq k).2) ∧
      Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e)) := by
  have : Nonempty (Fin n) := finNonempty e
  have hne : {a : ℝ | ∃ z : Pair n, e.unitPair z ∧ a = |e.pairing z|}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : sharpConst e = 0 := by rw [sharpConst_eq_sSup, h, Real.sSup_empty]
    linarith [sharpConst_pos e]
  have hex : ∀ k : ℕ, ∃ z : Pair n, e.unitPair z ∧
      sharpConst e - 1 / ((k : ℝ) + 1) < |e.pairing z| := by
    intro k
    have hlt : sharpConst e - 1 / ((k : ℝ) + 1) <
        sSup {a : ℝ | ∃ z : Pair n, e.unitPair z ∧ a = |e.pairing z|} := by
      rw [← sharpConst_eq_sSup]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨t, ⟨z, hz, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨z, hz, ht⟩
  choose z₀ hz₀ hgt₀ using hex
  let seq : ℕ → Pair n := fun k => (realStar (z₀ k).1, realStar (z₀ k).2)
  refine ⟨seq,
    fun k => unitPair_star e (hz₀ k),
    fun k => ⟨fun _ => ENNReal.toReal_nonneg,
      fun _ _ hx hxy => realStar_order (p_pos e) (hz₀ k).1 hx hxy⟩,
    fun k => ⟨fun _ => ENNReal.toReal_nonneg,
      fun _ _ hx hxy => realStar_order (r_pos e) (hz₀ k).2.1 hx hxy⟩, ?_⟩
  have hlow : Tendsto (fun k : ℕ => sharpConst e - 1 / ((k : ℝ) + 1)) atTop (𝓝 (sharpConst e)) := by
    simpa using (tendsto_const_nhds (x := sharpConst e)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun k => (hgt₀ k).le.trans (abs_pairing_le_pairing_realStar e (hz₀ k)))
    (fun k => (le_abs_self _).trans (abs_pairing_le_sharpConst_unit e (unitPair_star e (hz₀ k))))

end SetupAndBridge

/-! ## Section 2: Critical scaling invariance and median pinning -/

section ScalingAndMedian

variable {n : ℕ} (e : Exponents n)

/-- Critical `L^p × L^r` dilation of a pair `(f, g)` by radius `ρ > 0`. -/
def dilatePair (ρ : ℝ) (f : Pair n) : Pair n :=
  (fun x => ρ ^ ((n : ℝ) / e.p) * f.1 (ρ • x),
   fun y => ρ ^ ((n : ℝ) / e.r) * f.2 (ρ • y))

lemma memLp_dilate {p : ℝ} (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ) {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    MemLp (fun x => ρ ^ ((n : ℝ) / p) * f (ρ • x)) (ENNReal.ofReal p) volume := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hcomp : MemLp (fun x : Space n => f (ρ • x)) (ENNReal.ofReal p) volume := by
    have hqmp : Measure.QuasiMeasurePreserving (fun x : Space n => ρ • x) volume volume := by
      refine ⟨measurable_const_smul ρ, ?_⟩
      rw [Measure.map_addHaar_smul volume hρ.ne']
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    refine ⟨hf.1.comp_quasiMeasurePreserving hqmp, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    have hchg : (∫⁻ x : Space n, ‖f (ρ • x)‖ₑ ^ p) =
        ENNReal.ofReal |(ρ ^ Module.finrank ℝ (Space n))⁻¹| * ∫⁻ y : Space n, ‖f y‖ₑ ^ p := by
      simpa only [zero_add] using
        Measure.lintegral_comp_add_smul (volume : Measure (Space n)) (fun y => ‖f y‖ₑ ^ p) 0 hρ.ne'
    rw [hchg]
    have hlt : (∫⁻ y : Space n, ‖f y‖ₑ ^ p) < ⊤ :=
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hf.2
        |> fun h => by simpa only [ENNReal.toReal_ofReal hp.le] using h
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt).ne
  exact hcomp.const_mul _

lemma integral_abs_rpow_dilate {p : ℝ} (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ) (f : Space n → ℝ) :
    (∫ x : Space n, |ρ ^ ((n : ℝ) / p) * f (ρ • x)| ^ p) = ∫ y : Space n, |f y| ^ p := by
  have hrew : (fun x : Space n => |ρ ^ ((n : ℝ) / p) * f (ρ • x)| ^ p) =
      fun x => ρ ^ (n : ℝ) * |f (ρ • x)| ^ p := by
    funext x
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ _),
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (abs_nonneg _),
      ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ hp.ne']
  rw [hrew, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (hR := hρ.le) (volume : Measure (Space n)) (fun y => |f y| ^ p) ρ]
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul, Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ n).ne',
    one_mul]

lemma setIntegral_closedBall_dilate {p : ℝ} (hp : 0 < p) {ρ : ℝ} (hρ : 0 < ρ) (f : Space n → ℝ) :
    (∫ x in Metric.closedBall (0 : Space n) 1, |ρ ^ ((n : ℝ) / p) * f (ρ • x)| ^ p) =
      ∫ y in Metric.closedBall (0 : Space n) ρ, |f y| ^ p := by
  have hrew : (fun x : Space n => |ρ ^ ((n : ℝ) / p) * f (ρ • x)| ^ p) =
      fun x => ρ ^ (n : ℝ) * |f (ρ • x)| ^ p := by
    funext x
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ _),
      Real.mul_rpow (Real.rpow_pos_of_pos hρ _).le (abs_nonneg _),
      ← Real.rpow_mul hρ.le, div_mul_cancel₀ _ hp.ne']
  rw [hrew, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos (volume : Measure (Space n)) (fun y => |f y| ^ p)
      (Metric.closedBall (0 : Space n) 1) hρ]
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have hball : ρ • Metric.closedBall (0 : Space n) 1 = Metric.closedBall (0 : Space n) ρ := by
    ext y
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]; nlinarith
    · intro hy
      refine ⟨ρ⁻¹ • y, ?_, smul_inv_smul₀ hρ.ne' y⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
      exact (inv_mul_le_iff₀ hρ).mpr (by linarith)
  rw [hfin, hball, smul_eq_mul, Real.rpow_natCast, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]

theorem unitPair_dilate {ρ : ℝ} (hρ : 0 < ρ) {f : Pair n} (hf : e.unitPair f) :
    e.unitPair (dilatePair e ρ f) := by
  refine ⟨memLp_dilate (p_pos e) hρ hf.1, memLp_dilate (r_pos e) hρ hf.2.1, ?_, ?_⟩
  · dsimp only [dilatePair]; rw [integral_abs_rpow_dilate (p_pos e) hρ]; exact hf.2.2.1
  · dsimp only [dilatePair]; rw [integral_abs_rpow_dilate (r_pos e) hρ]; exact hf.2.2.2

/-- Exact scale invariance of the critical Stein–Weiss / HLS pairing. -/
theorem pairing_dilate {ρ : ℝ} (hρ : 0 < ρ) (f : Pair n) :
    e.pairing (dilatePair e ρ f) = e.pairing f := by
  unfold Exponents.pairing Exponents.potential dilatePair riesz
  have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have hinner : ∀ x : Space n,
      (∫ y : Space n, ‖x - y‖ ^ (-((n : ℝ) - e.α)) * ‖y‖ ^ (-e.γ) *
        (ρ ^ ((n : ℝ) / e.r) * f.2 (ρ • y))) =
      ρ ^ ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r - (n : ℝ)) *
        ∫ y' : Space n, ‖ρ • x - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y' := by
    intro x
    have hpt : ∀ y : Space n,
        ‖x - y‖ ^ (-((n : ℝ) - e.α)) * ‖y‖ ^ (-e.γ) * (ρ ^ ((n : ℝ) / e.r) * f.2 (ρ • y)) =
        ρ ^ ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r) *
          (‖ρ • x - ρ • y‖ ^ (-((n : ℝ) - e.α)) * ‖ρ • y‖ ^ (-e.γ) * f.2 (ρ • y)) := by
      intro y
      have h1 : ‖ρ • x - ρ • y‖ = ρ * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      have h2 : ‖ρ • y‖ = ρ * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      rw [h1, h2, Real.mul_rpow hρ.le (norm_nonneg _), Real.mul_rpow hρ.le (norm_nonneg _)]
      have hpow : ρ ^ ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r) *
          ρ ^ (-((n : ℝ) - e.α)) * ρ ^ (-e.γ) = ρ ^ ((n : ℝ) / e.r) := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
        congr 1; ring
      linear_combination (‖x - y‖ ^ (-((n : ℝ) - e.α)) * ‖y‖ ^ (-e.γ) * f.2 (ρ • y)) * hpow.symm
    simp_rw [hpt]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (hR := hρ.le) (volume : Measure (Space n))
        (fun y' => ‖ρ • x - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y') ρ,
      hfin, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast ρ n, ← Real.rpow_neg hρ.le,
      ← Real.rpow_add hρ]
    congr 2
  simp_rw [hinner]
  have houter : ∀ x : Space n,
      (ρ ^ ((n : ℝ) / e.p) * f.1 (ρ • x)) *
        (‖x‖ ^ (-e.β) * (ρ ^ ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r - (n : ℝ)) *
          ∫ y' : Space n, ‖ρ • x - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y')) =
      ρ ^ ((n : ℝ)) *
        (f.1 (ρ • x) * (‖ρ • x‖ ^ (-e.β) *
          ∫ y' : Space n, ‖ρ • x - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y')) := by
    intro x
    have h1 : ‖ρ • x‖ = ρ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    rw [h1, Real.mul_rpow hρ.le (norm_nonneg _)]
    have hexp : (n : ℝ) / e.p + ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r - (n : ℝ)) =
        (n : ℝ) + (-e.β) := by
      have hh := e.admissible.hyperbola
      have hn := (dim_pos e).ne'
      have hmul := congrArg (· * (n : ℝ)) hh
      field_simp [hn] at hmul
      have hdist : (1 / e.p + 1 / e.r) * (n : ℝ) = (n : ℝ) / e.p + (n : ℝ) / e.r := by ring
      linarith
    have hpow : ρ ^ ((n : ℝ) / e.p) * ρ ^ ((n : ℝ) - e.α + e.γ + (n : ℝ) / e.r - (n : ℝ)) =
        ρ ^ (n : ℝ) * ρ ^ (-e.β) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, hexp]
    linear_combination (f.1 (ρ • x) * ‖x‖ ^ (-e.β) *
      ∫ y' : Space n, ‖ρ • x - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y') * hpow
  simp_rw [houter]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (hR := hρ.le) (volume : Measure (Space n))
      (fun x' => f.1 x' * (‖x'‖ ^ (-e.β) *
        ∫ y' : Space n, ‖x' - y'‖ ^ (-((n : ℝ) - e.α)) * ‖y'‖ ^ (-e.γ) * f.2 y')) ρ,
    hfin, smul_eq_mul, Real.rpow_natCast, ← mul_assoc,
    mul_inv_cancel₀ (pow_pos hρ n).ne', one_mul]

/-- **Existence of a median radius `ρ > 0`** where `∫_{closedBall 0 ρ} |f|^p = 1/2`. -/
theorem exists_median_radius {f : Space n → ℝ}
    (hf : MemLp f (ENNReal.ofReal e.p) volume) (hnorm : (∫ x, |f x| ^ e.p) = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∫ x in Metric.closedBall (0 : Space n) ρ, |f x| ^ e.p) = 1 / 2 := by
  have := space_nontrivial e
  have hint : Integrable (fun x : Space n => |f x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
      hf.integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
  let Φ : ℝ → ℝ := fun R => ∫ x in Metric.closedBall (0 : Space n) R, |f x| ^ e.p
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [Metric.closedBall_zero, Measure.restrict_singleton, measure_singleton, zero_smul,
      integral_zero_measure]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_seqContinuous]
    intro u R hu
    let F : ℕ → Space n → ℝ := fun k => (Metric.closedBall (0 : Space n) (u k)).indicator
      (fun x => |f x| ^ e.p)
    let G : Space n → ℝ := (Metric.closedBall (0 : Space n) R).indicator (fun x => |f x| ^ e.p)
    have hΦ_eq : ∀ k, Φ (u k) = ∫ x, F k x := fun k =>
      (integral_indicator measurableSet_closedBall).symm
    have hΦR_eq : Φ R = ∫ x, G x := (integral_indicator measurableSet_closedBall).symm
    change Tendsto (fun k => Φ (u k)) atTop (𝓝 (Φ R))
    simp_rw [hΦ_eq, hΦR_eq]
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| ^ e.p)
      (fun k => (hint.indicator measurableSet_closedBall).aestronglyMeasurable) hint
      (fun k => ae_of_all _ fun x => ?_) ?_
    · dsimp only [F]
      by_cases hx : x ∈ Metric.closedBall (0 : Space n) (u k)
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
    · have hsphere : ∀ᵐ x : Space n ∂volume, x ∉ Metric.sphere (0 : Space n) R := by
        rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]; exact Measure.addHaar_sphere volume 0 R
      filter_upwards [hsphere] with x hx
      have hne : ‖x‖ ≠ R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ k in atTop, x ∈ Metric.closedBall (0 : Space n) (u k) :=
          (hu.eventually (Ioi_mem_nhds hlt)).mono fun k hk => by
            simpa [Metric.mem_closedBall, dist_zero_right] using hk.le
        have hxR : x ∈ Metric.closedBall (0 : Space n) R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le
        refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
        simp [F, G, Set.indicator_of_mem hk, Set.indicator_of_mem hxR]
      · have hev : ∀ᶠ k in atTop, x ∉ Metric.closedBall (0 : Space n) (u k) :=
          (hu.eventually (Iio_mem_nhds hgt)).mono fun k hk => by
            simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hk
        have hxR : x ∉ Metric.closedBall (0 : Space n) R := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hgt
        refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
        simp [F, G, Set.indicator_of_notMem hk, Set.indicator_of_notMem hxR]
  have hΦ_top : Tendsto (fun k : ℕ => Φ (k : ℝ)) atTop (𝓝 1) := by
    rw [← hnorm]
    have hΦ_eq : ∀ k : ℕ, Φ (k : ℝ) =
        ∫ x, (Metric.closedBall (0 : Space n) (k : ℝ)).indicator (fun y => |f y| ^ e.p) x :=
      fun k => (integral_indicator measurableSet_closedBall).symm
    simp_rw [hΦ_eq]
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| ^ e.p)
      (fun k => (hint.indicator measurableSet_closedBall).aestronglyMeasurable) hint
      (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ Metric.closedBall (0 : Space n) (k : ℝ)
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
      have hmem : x ∈ Metric.closedBall (0 : Space n) (k : ℝ) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact hN.le.trans (Nat.cast_le.mpr hk)
      dsimp only
      exact (Set.indicator_of_mem hmem (fun y => |f y| ^ e.p)).symm
  obtain ⟨N, hN⟩ := (hΦ_top.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (Φ 0) (Φ (N : ℝ)) := ⟨by linarith [hΦ0], hN.le⟩
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := intermediate_value_Icc (Nat.cast_nonneg N) hΦ_cont.continuousOn hmem
  have hρ_pos : 0 < ρ := by
    rcases eq_or_lt_of_le hρ_mem.1 with rfl | hpos
    · linarith [hΦ0, hρ_eq]
    · exact hpos
  exact ⟨ρ, hρ_pos, hρ_eq⟩

/-- **Existence of a median-normalized, nonnegative, radially nonincreasing maximizing sequence**
with `∫_{closedBall 0 1} |f_k|^p = 1/2` and `e.pairing (f_k, g_k) → sharpConst e`. -/
theorem exists_median_normalized_maximizing_seq :
    ∃ seq : ℕ → Pair n,
      (∀ k, e.unitPair (seq k)) ∧
      (∀ k, RadialAntitonePos (seq k).1) ∧
      (∀ k, RadialAntitonePos (seq k).2) ∧
      (∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |(seq k).1 x| ^ e.p) = 1 / 2) ∧
      Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e)) := by
  obtain ⟨seq₀, hunit₀, hrad1₀, hrad2₀, hlim₀⟩ := exists_radial_maximizing_seq e
  have hmed : ∀ k, ∃ ρ : ℝ, 0 < ρ ∧
      (∫ x in Metric.closedBall (0 : Space n) ρ, |(seq₀ k).1 x| ^ e.p) = 1 / 2 :=
    fun k => exists_median_radius e (hunit₀ k).1 (hunit₀ k).2.2.1
  choose ρ hρ_pos hρ_eq using hmed
  let seq : ℕ → Pair n := fun k => dilatePair e (ρ k) (seq₀ k)
  refine ⟨seq,
    fun k => unitPair_dilate e (hρ_pos k) (hunit₀ k),
    fun k => ⟨fun x => mul_nonneg (Real.rpow_pos_of_pos (hρ_pos k) _).le ((hrad1₀ k).1 _),
      fun x y hx hxy => mul_le_mul_of_nonneg_left ((hrad1₀ k).2 _ _
        (smul_ne_zero (hρ_pos k).ne' hx) (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k)]
          exact mul_le_mul_of_nonneg_left hxy (hρ_pos k).le))
        (Real.rpow_pos_of_pos (hρ_pos k) _).le⟩,
    fun k => ⟨fun y => mul_nonneg (Real.rpow_pos_of_pos (hρ_pos k) _).le ((hrad2₀ k).1 _),
      fun x y hx hxy => mul_le_mul_of_nonneg_left ((hrad2₀ k).2 _ _
        (smul_ne_zero (hρ_pos k).ne' hx) (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos k)]
          exact mul_le_mul_of_nonneg_left hxy (hρ_pos k).le))
        (Real.rpow_pos_of_pos (hρ_pos k) _).le⟩,
    fun k => by
      dsimp only [seq, dilatePair]
      rw [setIntegral_closedBall_dilate (p_pos e) (hρ_pos k)]
      exact hρ_eq k,
    by
      have heq : (fun k => e.pairing (seq k)) = fun k => e.pairing (seq₀ k) :=
        funext fun k => pairing_dilate e (hρ_pos k) (seq₀ k)
      rw [heq]; exact hlim₀⟩

end ScalingAndMedian

/-! ## Section 3: Radial pointwise decay, Helly selection, tail bounds & non-vanishing -/

section HellyAndNonVanishing

variable {n : ℕ} (e : Exponents n)

/-- **Radial pointwise decay envelope** from `HlsScout.radial_pow_mul_ball_le`:
every nonnegative radially nonincreasing `f ∈ L^p` with `∫ |f|^p ≤ M` obeys
`f x ≤ (M / (v_n ‖x‖^n))^{1/p}` at every `x ≠ 0`. -/
theorem radial_pointwise_decay (e : Exponents n) {p M : ℝ} (hp : 0 < p) (_hM : 0 ≤ M)
    {f : Space n → ℝ}
    (hf_mem : MemLp f (ENNReal.ofReal p) volume) (hf_rad : RadialAntitonePos f)
    (hf_norm : (∫ x, |f x| ^ p) ≤ M) {x : Space n} (hx : x ≠ 0) :
    f x ≤ (M / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n)) ^ (1 / p) := by
  have := space_nontrivial e
  let F : Space n → ℝ≥0∞ := fun y => if y = 0 then ⊤ else ENNReal.ofReal (f y)
  have hF_anti : ∀ y z : Space n, ‖y‖ ≤ ‖z‖ → F z ≤ F y := by
    intro y z hyz
    dsimp only [F]
    by_cases hy : y = 0
    · simp [hy]
    · have hz : z ≠ 0 := by
        intro hz0; rw [hz0, norm_zero] at hyz
        exact hy (norm_le_zero_iff.mp hyz)
      simp only [hy, hz, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal (hf_rad.2 y z hy hyz)
  have hF_ae : F =ᵐ[volume] fun y => ‖f y‖ₑ := by
    filter_upwards [ae_ne_zero e] with y hy
    simp only [F, hy, ↓reduceIte, Real.enorm_eq_ofReal (hf_rad.1 y)]
  have hpow := HlsScout.radial_pow_mul_ball_le (volume : Measure (Space n)) hF_anti hp.le x
  have hint_eq : (∫⁻ y, F y ^ p) = ENNReal.ofReal (∫ y, |f y| ^ p) := by
    have hint : Integrable (fun y => |f y| ^ p) volume := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
        hf_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    calc (∫⁻ y, F y ^ p) = ∫⁻ y, ‖f y‖ₑ ^ p :=
          lintegral_congr_ae (hF_ae.mono fun y hy => by dsimp only; rw [hy])
      _ = ENNReal.ofReal (∫ y, |f y| ^ p) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)]
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.norm_eq_abs, ofReal_norm]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hball_eq : volume (Metric.ball (0 : Space n) ‖x‖) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n) := by
    rw [Measure.addHaar_ball_of_pos volume 0 hxpos]
    have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    rw [hfin, ENNReal.ofReal_mul measureReal_nonneg, mul_comm,
      Measure.real, ENNReal.ofReal_toReal volume_ball_one_lt_top.ne]
  have hFx : F x = ENNReal.ofReal (f x) := by simp [F, hx]
  rw [hFx, hint_eq, hball_eq, ENNReal.ofReal_rpow_of_nonneg (hf_rad.1 x) hp.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_rad.1 x) _)] at hpow
  have hreal : f x ^ p * (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n) ≤ M := by
    have hle := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _)).mp hpow
    exact hle.trans hf_norm
  have hden : 0 < volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n :=
    mul_pos (volume_real_ball_one_pos e) (pow_pos hxpos n)
  have hdiv : f x ^ p ≤ M / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n) :=
    (le_div_iff₀ hden).mpr hreal
  calc f x = (f x ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (hf_rad.1 x), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n)) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hf_rad.1 x) _) hdiv (by positivity)

/-- **Joint radial Helly selection** via `HlsScout.radial_selection_pair`: any sequence of
radially nonincreasing unit pairs has a subsequence converging pointwise at EVERY `x ≠ 0`
to a nonnegative radially nonincreasing limit pair `(F, G)` obeying the same radial decay
envelopes. -/
theorem radial_helly_selection_pair {seq : ℕ → Pair n}
    (hunit : ∀ k, e.unitPair (seq k))
    (hrad1 : ∀ k, RadialAntitonePos (seq k).1)
    (hrad2 : ∀ k, RadialAntitonePos (seq k).2) :
    ∃ (φ : ℕ → ℕ) (F G : Space n → ℝ),
      StrictMono φ ∧
      RadialAntitonePos F ∧ RadialAntitonePos G ∧
      (∀ x ≠ 0, Tendsto (fun k => (seq (φ k)).1 x) atTop (𝓝 (F x))) ∧
      (∀ y ≠ 0, Tendsto (fun k => (seq (φ k)).2 y) atTop (𝓝 (G y))) := by
  let e₀ : Space n := EuclideanSpace.single ⟨0, nat_dim_pos e⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let u : ℕ → Ioi (0 : ℝ) → ℝ≥0∞ := fun k t => ENNReal.ofReal ((seq k).1 (t.1 • e₀))
  let v : ℕ → Ioi (0 : ℝ) → ℝ≥0∞ := fun k t => ENNReal.ofReal ((seq k).2 (t.1 • e₀))
  have hu : ∀ k, Antitone (u k) := by
    intro k t₁ t₂ ht
    refine ENNReal.ofReal_le_ofReal ((hrad1 k).2 (t₁.1 • e₀) (t₂.1 • e₀) ?_ ?_)
    · exact smul_ne_zero t₁.2.ne' (by intro h0; rw [h0, norm_zero] at he₀; norm_num at he₀)
    · rw [norm_smul, norm_smul, he₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos t₁.2, abs_of_pos t₂.2]
      exact ht
  have hv : ∀ k, Antitone (v k) := by
    intro k t₁ t₂ ht
    refine ENNReal.ofReal_le_ofReal ((hrad2 k).2 (t₁.1 • e₀) (t₂.1 • e₀) ?_ ?_)
    · exact smul_ne_zero t₁.2.ne' (by intro h0; rw [h0, norm_zero] at he₀; norm_num at he₀)
    · rw [norm_smul, norm_smul, he₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos t₁.2, abs_of_pos t₂.2]
      exact ht
  obtain ⟨φ, U, V, hφ, hU_anti, hV_anti, hU_lim, hV_lim⟩ :=
    HlsScout.radial_selection_pair u v hu hv
  -- Uniform radial decay guarantees U t < ⊤ and V t < ⊤ for every t > 0
  have hU_fin : ∀ t : Ioi (0 : ℝ), U t ≠ ⊤ := by
    intro t
    have hte₀ : t.1 • e₀ ≠ 0 :=
      smul_ne_zero t.2.ne' (by intro h0; rw [h0, norm_zero] at he₀; norm_num at he₀)
    have hbd : ∀ k, u (φ k) t ≤ ENNReal.ofReal
        ((1 / (volume.real (Metric.ball (0 : Space n) 1) * ‖t.1 • e₀‖ ^ n)) ^ (1 / e.p)) :=
      fun k => ENNReal.ofReal_le_ofReal (radial_pointwise_decay e (p_pos e) zero_le_one
        (hunit (φ k)).1 (hrad1 (φ k)) (hunit (φ k)).2.2.1.le hte₀)
    have hUle := le_of_tendsto (hU_lim t) (Eventually.of_forall hbd)
    exact (hUle.trans_lt ENNReal.ofReal_lt_top).ne
  have hV_fin : ∀ t : Ioi (0 : ℝ), V t ≠ ⊤ := by
    intro t
    have hte₀ : t.1 • e₀ ≠ 0 :=
      smul_ne_zero t.2.ne' (by intro h0; rw [h0, norm_zero] at he₀; norm_num at he₀)
    have hbd : ∀ k, v (φ k) t ≤ ENNReal.ofReal
        ((1 / (volume.real (Metric.ball (0 : Space n) 1) * ‖t.1 • e₀‖ ^ n)) ^ (1 / e.r)) :=
      fun k => ENNReal.ofReal_le_ofReal (radial_pointwise_decay e (r_pos e) zero_le_one
        (hunit (φ k)).2.1 (hrad2 (φ k)) (hunit (φ k)).2.2.2.le hte₀)
    have hVle := le_of_tendsto (hV_lim t) (Eventually.of_forall hbd)
    exact (hVle.trans_lt ENNReal.ofReal_lt_top).ne
  let F : Space n → ℝ := fun x => if h : 0 < ‖x‖ then (U ⟨‖x‖, h⟩).toReal else 0
  let G : Space n → ℝ := fun y => if h : 0 < ‖y‖ then (V ⟨‖y‖, h⟩).toReal else 0
  have hradial_eq : ∀ (f : Space n → ℝ), RadialAntitonePos f → ∀ x : Space n, x ≠ 0 →
      f x = f (‖x‖ • e₀) := by
    intro f hf x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hxe₀ : ‖x‖ • e₀ ≠ 0 :=
      smul_ne_zero hxpos.ne' (by intro h0; rw [h0, norm_zero] at he₀; norm_num at he₀)
    have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_pos hxpos]
    exact le_antisymm (hf.2 _ _ hxe₀ hnorm.le) (hf.2 _ _ hx hnorm.ge)
  refine ⟨φ, F, G, hφ, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => by dsimp only [F]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
      fun x y hx hxy => ?_⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hypos : 0 < ‖y‖ := lt_of_lt_of_le hxpos hxy
    simp only [F, hxpos, hypos, ↓reduceDIte]
    exact ENNReal.toReal_mono (hU_fin ⟨‖x‖, hxpos⟩) (hU_anti hxy)
  · refine ⟨fun y => by dsimp only [G]; split_ifs; exact ENNReal.toReal_nonneg; exact le_rfl,
      fun x y hx hxy => ?_⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hypos : 0 < ‖y‖ := lt_of_lt_of_le hxpos hxy
    simp only [G, hxpos, hypos, ↓reduceDIte]
    exact ENNReal.toReal_mono (hV_fin ⟨‖x‖, hxpos⟩) (hV_anti hxy)
  · intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have heq : (fun k => (seq (φ k)).1 x) = fun k => (u (φ k) ⟨‖x‖, hxpos⟩).toReal := by
      funext k
      dsimp only [u]
      rw [ENNReal.toReal_ofReal ((hrad1 (φ k)).1 _), hradial_eq _ (hrad1 (φ k)) x hx]
    have hFx : F x = (U ⟨‖x‖, hxpos⟩).toReal := by simp only [F, hxpos, ↓reduceDIte]
    rw [heq, hFx]
    exact (ENNReal.tendsto_toReal (hU_fin ⟨‖x‖, hxpos⟩)).comp (hU_lim ⟨‖x‖, hxpos⟩)
  · intro y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have heq : (fun k => (seq (φ k)).2 y) = fun k => (v (φ k) ⟨‖y‖, hypos⟩).toReal := by
      funext k
      dsimp only [v]
      rw [ENNReal.toReal_ofReal ((hrad2 (φ k)).1 _), hradial_eq _ (hrad2 (φ k)) y hy]
    have hGy : G y = (V ⟨‖y‖, hypos⟩).toReal := by simp only [G, hypos, ↓reduceDIte]
    rw [heq, hGy]
    exact (ENNReal.tendsto_toReal (hV_fin ⟨‖y‖, hypos⟩)).comp (hV_lim ⟨‖y‖, hypos⟩)

/-- Separated inner-to-outer cross-term estimate: for `0 < d < 1/2`, `f` supported on `ball 0 d`,
and `g` supported on `(closedBall 0 1)ᶜ`, the Stein–Weiss pairing decays as `O(d^{a - β})`. -/
theorem cross_inner_outer_le :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {d : ℝ}, 0 < d → d < 1 / 2 → ∀ {f g : Space n → ℝ},
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.r) volume →
      |e.pairing ((Metric.ball (0 : Space n) d).indicator f,
        (Metric.closedBall (0 : Space n) 1)ᶜ.indicator g)| ≤
        K₁ * d ^ (e.a - e.β) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := by
  have := space_nontrivial e
  have hp := p_pos e
  have hr := r_pos e
  have hn_fin : (Module.finrank ℝ (Space n) : ℝ) = (n : ℝ) := by simp [Space]
  have hpc : 0 < e.P + 1 := pConj_pos e
  have hrc : 0 < e.Q + 1 := rConj_pos e
  have hA : 0 < e.a - e.β := A_pos e
  have hexp1 : -((Module.finrank ℝ (Space n) : ℝ)) < -e.β * (e.P + 1) := by
    rw [hn_fin]
    have ha : e.a * (e.P + 1) = (n : ℝ) := by dsimp [Exponents.a]; field_simp [hpc.ne']
    have hmul : e.β * (e.P + 1) < e.a * (e.P + 1) := mul_lt_mul_of_pos_right (by linarith) hpc
    linarith
  have hexp2 : -(((n : ℝ) - e.α) + e.γ) * (e.Q + 1) < -((Module.finrank ℝ (Space n) : ℝ)) := by
    rw [hn_fin]
    have hb : e.b * (e.Q + 1) = (n : ℝ) := by dsimp [Exponents.b]; field_simp [hrc.ne']
    have hsum : (e.a - e.β) + (e.b - e.γ) = (n : ℝ) - e.α := (Riesz.steinWeiss e.admissible).sumAB
    have hgt : e.b < ((n : ℝ) - e.α) + e.γ := by linarith
    have hmul : e.b * (e.Q + 1) < (((n : ℝ) - e.α) + e.γ) * (e.Q + 1) :=
      mul_lt_mul_of_pos_right hgt hrc
    linarith
  set C1 : ℝ≥0∞ :=
    (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) + (-e.β * (e.P + 1)))) *
      volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.P + 1))
  set C2 : ℝ≥0∞ :=
    (ENNReal.ofReal ((n : ℝ) * (1 : ℝ) ^ ((n : ℝ) + -(((n : ℝ) - e.α) + e.γ) * (e.Q + 1)) /
      -((n : ℝ) + -(((n : ℝ) - e.α) + e.γ) * (e.Q + 1))) *
      volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.Q + 1))
  set K_enn : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * C1 * C2
  have hC1_lt : C1 < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ball_one_lt_top).ne
  have hC2_lt : C2 < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ball_one_lt_top).ne
  have hK_lt : K_enn < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1_lt) hC2_lt
  refine ⟨K_enn.toReal + 1, by positivity, ?_⟩
  intro d hd0 hd_half f g hf hg
  let f₁ := (Metric.ball (0 : Space n) d).indicator f
  let g₂ := (Metric.closedBall (0 : Space n) 1)ᶜ.indicator g
  have hf₁ : MemLp f₁ (ENNReal.ofReal e.p) volume := hf.indicator measurableSet_ball
  have hg₂ : MemLp g₂ (ENNReal.ofReal e.r) volume := hg.indicator measurableSet_closedBall.compl
  have hle_enn : ‖e.pairing (f₁, g₂)‖ₑ ≤
      K_enn * ENNReal.ofReal (d ^ (e.a - e.β)) *
        eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume := by
    rw [pairing_eq_integral_prod e hf₁ hg₂]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hprod_bound : (∫⁻ p : Space n × Space n,
        ‖f₁ p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * g₂ p.2‖ₑ
        ∂(volume.prod volume)) ≤
        ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
          (∫⁻ x in Metric.ball (0 : Space n) d, ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) *
          (∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ,
            ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) := by
      have hprod_eq :
          ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
            (∫⁻ x in Metric.ball (0 : Space n) d, ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) *
            (∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ,
              ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) =
          ∫⁻ p : Space n × Space n,
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              ((Metric.ball (0 : Space n) d).indicator (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) p.1 *
                (Metric.ball (0 : Space n) 1)ᶜ.indicator
                  (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) p.2)
          ∂(volume.prod volume) := by
        have hm1 : AEMeasurable ((Metric.ball (0 : Space n) d).indicator
            (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β))) volume :=
          (hf.1.enorm.mul (measurable_id.enorm.pow_const _).aemeasurable).indicator measurableSet_ball
        have hm2 : AEMeasurable ((Metric.ball (0 : Space n) 1)ᶜ.indicator
            (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ)))) volume :=
          (hg.1.enorm.mul (measurable_id.enorm.pow_const _).aemeasurable).indicator
            measurableSet_ball.compl
        have hprod_meas : AEMeasurable (fun p : Space n × Space n =>
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              ((Metric.ball (0 : Space n) d).indicator (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) p.1 *
                (Metric.ball (0 : Space n) 1)ᶜ.indicator
                  (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) p.2))
            (volume.prod volume) :=
          AEMeasurable.const_mul (hm1.comp_fst.mul hm2.comp_snd) _
        rw [lintegral_prod _ hprod_meas]
        simp_rw [← mul_assoc]
        have hinner : ∀ x : Space n,
            (∫⁻ y, ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              (Metric.ball (0 : Space n) d).indicator (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) x *
              (Metric.ball (0 : Space n) 1)ᶜ.indicator
                (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) y) =
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              (Metric.ball (0 : Space n) d).indicator (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) x *
              ∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ,
                ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ)) := by
          intro x
          rw [lintegral_const_mul'' _ hm2, lintegral_indicator measurableSet_ball.compl]
        simp_rw [hinner]
        rw [lintegral_mul_const'' _ (AEMeasurable.const_mul hm1 _),
          lintegral_const_mul'' _ hm1, lintegral_indicator measurableSet_ball]
      rw [hprod_eq]
      refine lintegral_mono fun p => ?_
      rcases p with ⟨x, y⟩
      by_cases hx : x ∈ Metric.ball (0 : Space n) d
      · by_cases hy : y ∈ (Metric.closedBall (0 : Space n) 1)ᶜ
        · have hy' : y ∈ (Metric.ball (0 : Space n) 1)ᶜ :=
            fun h => hy (Metric.ball_subset_closedBall h)
          dsimp only [f₁, g₂, riesz]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_mem hx, Set.indicator_of_mem hy']
          have hxlt : ‖x‖ < d := by simpa [Metric.mem_ball] using hx
          have hygt : 1 < ‖y‖ := by simpa [Metric.mem_closedBall] using hy
          have hypos : 0 < ‖y‖ := by linarith
          have hdist : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have h1 := norm_sub_norm_le y x
            rw [norm_sub_rev] at h1
            linarith
          have hxypos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hypos) hdist
          have hker : ‖‖x - y‖ ^ (-((n : ℝ) - e.α))‖ₑ ≤
              ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * ‖y‖ₑ ^ (-((n : ℝ) - e.α)) := by
            have hr : ‖x - y‖ ^ (-((n : ℝ) - e.α)) ≤ (‖y‖ / 2) ^ (-((n : ℝ) - e.α)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hypos) hdist (neg_nonpos.mpr (lambda_pos e).le)
            have hr' : (‖y‖ / 2) ^ (-((n : ℝ) - e.α)) =
                2 ^ ((n : ℝ) - e.α) * ‖y‖ ^ (-((n : ℝ) - e.α)) := by
              rw [Real.div_rpow hypos.le (by norm_num),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
            rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hxypos.le _),
              ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hypos,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
            exact ENNReal.ofReal_le_ofReal (hr.trans_eq hr')
          have hxβ : ‖‖x‖ ^ (-e.β)‖ₑ ≤ ‖x‖ₑ ^ (-e.β) := by
            by_cases hx0 : x = 0
            · rw [hx0, norm_zero, enorm_zero]
              rcases eq_or_lt_of_le e.admissible.left with hβ0 | hβp
              · simp [← hβ0]
              · simp [Real.zero_rpow (neg_ne_zero.mpr hβp.ne'),
                  ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hβp)]
            · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hp.le _),
                ← ENNReal.ofReal_rpow_of_pos hp, ofReal_norm]
          have hyγ : ‖‖y‖ ^ (-e.γ)‖ₑ = ‖y‖ₑ ^ (-e.γ) := by
            rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hypos.le _),
              ← ENNReal.ofReal_rpow_of_pos hypos, ofReal_norm]
          have hy_comb : ‖y‖ₑ ^ (-((n : ℝ) - e.α)) * ‖y‖ₑ ^ (-e.γ) =
              ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ)) := by
            rw [← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr (norm_pos_iff.mp hypos)) enorm_ne_top]
            congr 1; ring
          rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul, hyγ]
          calc ‖f x‖ₑ * ‖‖x‖ ^ (-e.β)‖ₑ * ‖‖x - y‖ ^ (-((n : ℝ) - e.α))‖ₑ * ‖y‖ₑ ^ (-e.γ) * ‖g y‖ₑ
              ≤ ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β) *
                  (ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * ‖y‖ₑ ^ (-((n : ℝ) - e.α))) *
                  ‖y‖ₑ ^ (-e.γ) * ‖g y‖ₑ := by gcongr
            _ = ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
                  ((‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) *
                    (‖g y‖ₑ * (‖y‖ₑ ^ (-((n : ℝ) - e.α)) * ‖y‖ₑ ^ (-e.γ)))) := by ring
            _ = _ := by rw [hy_comb]
        · dsimp only [g₂]; rw [Set.indicator_of_notMem hy]; simp
      · dsimp only [f₁]; rw [Set.indicator_of_notMem hx]; simp
    refine hprod_bound.trans ?_
    -- Apply Hölder on each factor
    have hH1 : (∫⁻ x in Metric.ball (0 : Space n) d, ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) ≤
        eLpNorm f (ENNReal.ofReal e.p) volume * (C1 * ENNReal.ofReal (d ^ (e.a - e.β))) := by
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (Metric.ball (0 : Space n) d)) (holderConjugate_p e)
        hf.1.enorm.restrict (measurable_id.enorm.pow_const (-e.β)).aemeasurable
      simp only [Pi.mul_apply, id_eq] at hH
      have hpow : (fun x : Space n => (‖x‖ₑ ^ (-e.β)) ^ (e.P + 1)) =
          fun x => ‖x‖ₑ ^ (-e.β * (e.P + 1)) := funext fun x => (ENNReal.rpow_mul _ _ _).symm
      rw [hpow, PDEResLib.lintegral_ball_norm_rpow volume hexp1 hd0, hn_fin] at hH
      have hden : 0 < (n : ℝ) + -e.β * (e.P + 1) := by rw [← hn_fin]; linarith
      have hsplit : (n : ℝ) * d ^ ((n : ℝ) + -e.β * (e.P + 1)) / ((n : ℝ) + -e.β * (e.P + 1)) =
          ((n : ℝ) / ((n : ℝ) + -e.β * (e.P + 1))) * d ^ ((n : ℝ) + -e.β * (e.P + 1)) := by ring
      have heval : (ENNReal.ofReal ((n : ℝ) * d ^ ((n : ℝ) + -e.β * (e.P + 1)) /
          ((n : ℝ) + -e.β * (e.P + 1))) * volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.P + 1)) =
          C1 * ENNReal.ofReal (d ^ (e.a - e.β)) := by
        rw [hsplit, ENNReal.ofReal_mul (by positivity), mul_right_comm,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hd0 _),
          ← Real.rpow_mul hd0.le]
        refine congrArg (C1 * ·) (congrArg ENNReal.ofReal (congrArg (d ^ ·) ?_))
        have ha : e.a = (n : ℝ) / (e.P + 1) := rfl
        rw [ha, add_mul, neg_mul, neg_mul, mul_assoc, mul_one_div_cancel hpc.ne', mul_one,
          mul_one_div, sub_eq_add_neg]
      have hf_le : (∫⁻ x in Metric.ball (0 : Space n) d, ‖f x‖ₑ ^ e.p) ^ (1 / e.p) ≤
          eLpNorm f (ENNReal.ofReal e.p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (p_pos e).le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      rw [heval] at hH
      exact hH.trans (mul_le_mul' hf_le le_rfl)
    have hH2 : (∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ,
        ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) ≤
        eLpNorm g (ENNReal.ofReal e.r) volume * C2 := by
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (Metric.ball (0 : Space n) 1)ᶜ) (holderConjugate_r e)
        hg.1.enorm.restrict (measurable_id.enorm.pow_const (-(((n : ℝ) - e.α) + e.γ))).aemeasurable
      simp only [Pi.mul_apply, id_eq] at hH
      have hpow : (fun y : Space n => (‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ))) ^ (e.Q + 1)) =
          fun y => ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ) * (e.Q + 1)) :=
        funext fun y => (ENNReal.rpow_mul _ _ _).symm
      rw [hpow, PDEResLib.lintegral_compl_ball_norm_rpow volume hexp2 zero_lt_one, hn_fin] at hH
      have hg_le : (∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ, ‖g y‖ₑ ^ e.r) ^ (1 / e.r) ≤
          eLpNorm g (ENNReal.ofReal e.r) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_r_ne_zero e) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (r_pos e).le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      exact hH.trans (mul_le_mul' hg_le le_rfl)
    calc ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
          (∫⁻ x in Metric.ball (0 : Space n) d, ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β)) *
          (∫⁻ y in (Metric.ball (0 : Space n) 1)ᶜ,
            ‖g y‖ₑ * ‖y‖ₑ ^ (-(((n : ℝ) - e.α) + e.γ)))
        ≤ ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
            (eLpNorm f (ENNReal.ofReal e.p) volume * (C1 * ENNReal.ofReal (d ^ (e.a - e.β)))) *
            (eLpNorm g (ENNReal.ofReal e.r) volume * C2) := by gcongr
      _ = K_enn * ENNReal.ofReal (d ^ (e.a - e.β)) *
            eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume := by
          dsimp only [K_enn]; ring
  have htop : K_enn * ENNReal.ofReal (d ^ (e.a - e.β)) *
      eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK_lt ENNReal.ofReal_lt_top) hf.2) hg.2).ne
  have hreal := ENNReal.toReal_mono htop hle_enn
  rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hd0.le _),
    eLpNorm_toReal_eq (p_pos e) hf, eLpNorm_toReal_eq (r_pos e) hg] at hreal
  calc |e.pairing (f₁, g₂)|
      ≤ K_enn.toReal * d ^ (e.a - e.β) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := hreal
    _ ≤ (K_enn.toReal + 1) * d ^ (e.a - e.β) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := by
        have h1 : 0 ≤ d ^ (e.a - e.β) := Real.rpow_nonneg hd0.le _
        have h2 : 0 ≤ (∫ x, |f x| ^ e.p) ^ (1 / e.p) :=
          Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
        have h3 : 0 ≤ (∫ y, |g y| ^ e.r) ^ (1 / e.r) :=
          Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
        gcongr; linarith

/-- Separated outer-to-inner cross-term estimate: for `R > 2`, `f` supported on `(closedBall 0 R)ᶜ`,
and `g` supported on `closedBall 0 1`, the Stein–Weiss pairing decays as `O(R^{-(b - γ)})`. -/
theorem cross_outer_inner_le :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ {R : ℝ}, 2 < R → ∀ {f g : Space n → ℝ},
      MemLp f (ENNReal.ofReal e.p) volume → MemLp g (ENNReal.ofReal e.r) volume →
      |e.pairing ((Metric.closedBall (0 : Space n) R)ᶜ.indicator f,
        (Metric.closedBall (0 : Space n) 1).indicator g)| ≤
        K₂ * R ^ (-(e.b - e.γ)) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := by
  have := space_nontrivial e
  have hp := p_pos e
  have hr := r_pos e
  have hn_fin : (Module.finrank ℝ (Space n) : ℝ) = (n : ℝ) := by simp [Space]
  have hpc : 0 < e.P + 1 := pConj_pos e
  have hrc : 0 < e.Q + 1 := rConj_pos e
  have hB : 0 < e.b - e.γ := B_pos e
  have hexp1 : -(((n : ℝ) - e.α) + e.β) * (e.P + 1) < -((Module.finrank ℝ (Space n) : ℝ)) := by
    rw [hn_fin]
    have ha : e.a * (e.P + 1) = (n : ℝ) := by dsimp [Exponents.a]; field_simp [hpc.ne']
    have hsum : (e.a - e.β) + (e.b - e.γ) = (n : ℝ) - e.α := (Riesz.steinWeiss e.admissible).sumAB
    have hgt : e.a < ((n : ℝ) - e.α) + e.β := by linarith
    have hmul : e.a * (e.P + 1) < (((n : ℝ) - e.α) + e.β) * (e.P + 1) :=
      mul_lt_mul_of_pos_right hgt hpc
    linarith
  have hexp2 : -((Module.finrank ℝ (Space n) : ℝ)) < -e.γ * (e.Q + 1) := by
    rw [hn_fin]
    have hb : e.b * (e.Q + 1) = (n : ℝ) := by dsimp [Exponents.b]; field_simp [hrc.ne']
    have hmul : e.γ * (e.Q + 1) < e.b * (e.Q + 1) := mul_lt_mul_of_pos_right (by linarith) hrc
    linarith
  set C1 : ℝ≥0∞ :=
    (ENNReal.ofReal ((n : ℝ) / -((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1))) *
      volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.P + 1))
  set C2 : ℝ≥0∞ :=
    (ENNReal.ofReal ((n : ℝ) * (1 : ℝ) ^ ((n : ℝ) + -e.γ * (e.Q + 1)) /
      ((n : ℝ) + -e.γ * (e.Q + 1))) *
      volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.Q + 1))
  set K_enn : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * C1 * C2
  have hC1_lt : C1 < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ball_one_lt_top).ne
  have hC2_lt : C2 < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_ball_one_lt_top).ne
  have hK_lt : K_enn < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1_lt) hC2_lt
  refine ⟨K_enn.toReal + 1, by positivity, ?_⟩
  intro R hR2 f g hf hg
  have hR0 : 0 < R := by linarith
  let f₃ := (Metric.closedBall (0 : Space n) R)ᶜ.indicator f
  let g₁ := (Metric.closedBall (0 : Space n) 1).indicator g
  have hf₃ : MemLp f₃ (ENNReal.ofReal e.p) volume := hf.indicator measurableSet_closedBall.compl
  have hg₁ : MemLp g₁ (ENNReal.ofReal e.r) volume := hg.indicator measurableSet_closedBall
  have hle_enn : ‖e.pairing (f₃, g₁)‖ₑ ≤
      K_enn * ENNReal.ofReal (R ^ (-(e.b - e.γ))) *
        eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume := by
    rw [pairing_eq_integral_prod e hf₃ hg₁]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hprod_bound : (∫⁻ p : Space n × Space n,
        ‖f₃ p.1 * ‖p.1‖ ^ (-e.β) * riesz ((n : ℝ) - e.α) p.1 p.2 * ‖p.2‖ ^ (-e.γ) * g₁ p.2‖ₑ
        ∂(volume.prod volume)) ≤
        ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
          (∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ,
            ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) *
          (∫⁻ y in Metric.closedBall (0 : Space n) 1, ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) := by
      have hprod_eq :
          ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
            (∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ,
              ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) *
            (∫⁻ y in Metric.closedBall (0 : Space n) 1, ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) =
          ∫⁻ p : Space n × Space n,
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              ((Metric.ball (0 : Space n) R)ᶜ.indicator
                (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) p.1 *
                (Metric.closedBall (0 : Space n) 1).indicator
                  (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) p.2)
          ∂(volume.prod volume) := by
        have hm1 : AEMeasurable ((Metric.ball (0 : Space n) R)ᶜ.indicator
            (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β)))) volume :=
          (hf.1.enorm.mul (measurable_id.enorm.pow_const _).aemeasurable).indicator
            measurableSet_ball.compl
        have hm2 : AEMeasurable ((Metric.closedBall (0 : Space n) 1).indicator
            (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ))) volume :=
          (hg.1.enorm.mul (measurable_id.enorm.pow_const _).aemeasurable).indicator
            measurableSet_closedBall
        have hprod_meas : AEMeasurable (fun p : Space n × Space n =>
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              ((Metric.ball (0 : Space n) R)ᶜ.indicator
                (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) p.1 *
                (Metric.closedBall (0 : Space n) 1).indicator
                  (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) p.2))
            (volume.prod volume) :=
          AEMeasurable.const_mul (hm1.comp_fst.mul hm2.comp_snd) _
        rw [lintegral_prod _ hprod_meas]
        simp_rw [← mul_assoc]
        have hinner : ∀ x : Space n,
            (∫⁻ y, ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              (Metric.ball (0 : Space n) R)ᶜ.indicator
                (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) x *
              (Metric.closedBall (0 : Space n) 1).indicator
                (fun y => ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) y) =
            ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
              (Metric.ball (0 : Space n) R)ᶜ.indicator
                (fun x => ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) x *
              ∫⁻ y in Metric.closedBall (0 : Space n) 1, ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ) := by
          intro x
          rw [lintegral_const_mul'' _ hm2, lintegral_indicator measurableSet_closedBall]
        simp_rw [hinner]
        rw [lintegral_mul_const'' _ (AEMeasurable.const_mul hm1 _),
          lintegral_const_mul'' _ hm1, lintegral_indicator measurableSet_ball.compl]
      rw [hprod_eq]
      refine lintegral_mono fun p => ?_
      rcases p with ⟨x, y⟩
      by_cases hx : x ∈ (Metric.closedBall (0 : Space n) R)ᶜ
      · by_cases hy : y ∈ Metric.closedBall (0 : Space n) 1
        · have hx' : x ∈ (Metric.ball (0 : Space n) R)ᶜ :=
            fun h => hx (Metric.ball_subset_closedBall h)
          dsimp only [f₃, g₁, riesz]
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_mem hx', Set.indicator_of_mem hy]
          have hxgt : R < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
          have hyle : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
          have hxpos : 0 < ‖x‖ := by linarith
          have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by
            have h1 := norm_sub_norm_le x y
            linarith
          have hxypos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hxpos) hdist
          have hker : ‖‖x - y‖ ^ (-((n : ℝ) - e.α))‖ₑ ≤
              ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * ‖x‖ₑ ^ (-((n : ℝ) - e.α)) := by
            have hr : ‖x - y‖ ^ (-((n : ℝ) - e.α)) ≤ (‖x‖ / 2) ^ (-((n : ℝ) - e.α)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hxpos) hdist (neg_nonpos.mpr (lambda_pos e).le)
            have hr' : (‖x‖ / 2) ^ (-((n : ℝ) - e.α)) =
                2 ^ ((n : ℝ) - e.α) * ‖x‖ ^ (-((n : ℝ) - e.α)) := by
              rw [Real.div_rpow hxpos.le (by norm_num),
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
            rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hxypos.le _),
              ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxpos,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
            exact ENNReal.ofReal_le_ofReal (hr.trans_eq hr')
          have hxβ : ‖‖x‖ ^ (-e.β)‖ₑ = ‖x‖ₑ ^ (-e.β) := by
            rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hxpos.le _),
              ← ENNReal.ofReal_rpow_of_pos hxpos, ofReal_norm]
          have hyγ : ‖‖y‖ ^ (-e.γ)‖ₑ ≤ ‖y‖ₑ ^ (-e.γ) := by
            by_cases hy0 : y = 0
            · rw [hy0, norm_zero, enorm_zero]
              rcases eq_or_lt_of_le e.admissible.right with hγ0 | hγp
              · simp [← hγ0]
              · simp [Real.zero_rpow (neg_ne_zero.mpr hγp.ne'),
                  ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hγp)]
            · have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
              rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hp.le _),
                ← ENNReal.ofReal_rpow_of_pos hp, ofReal_norm]
          have hx_comb : ‖x‖ₑ ^ (-e.β) * ‖x‖ₑ ^ (-((n : ℝ) - e.α)) =
              ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β)) := by
            rw [← ENNReal.rpow_add _ _ (enorm_ne_zero.mpr (norm_pos_iff.mp hxpos)) enorm_ne_top]
            congr 1; ring
          rw [enorm_mul, enorm_mul, enorm_mul, enorm_mul, hxβ]
          calc ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β) * ‖‖x - y‖ ^ (-((n : ℝ) - e.α))‖ₑ * ‖‖y‖ ^ (-e.γ)‖ₑ * ‖g y‖ₑ
              ≤ ‖f x‖ₑ * ‖x‖ₑ ^ (-e.β) *
                  (ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) * ‖x‖ₑ ^ (-((n : ℝ) - e.α))) *
                  ‖y‖ₑ ^ (-e.γ) * ‖g y‖ₑ := by gcongr
            _ = ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
                  ((‖f x‖ₑ * (‖x‖ₑ ^ (-e.β) * ‖x‖ₑ ^ (-((n : ℝ) - e.α)))) *
                    (‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ))) := by ring
            _ = _ := by rw [hx_comb]
        · dsimp only [g₁]; rw [Set.indicator_of_notMem hy]; simp
      · dsimp only [f₃]; rw [Set.indicator_of_notMem hx]; simp
    refine hprod_bound.trans ?_
    have hH1 : (∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ,
        ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) ≤
        eLpNorm f (ENNReal.ofReal e.p) volume * (C1 * ENNReal.ofReal (R ^ (-(e.b - e.γ)))) := by
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (Metric.ball (0 : Space n) R)ᶜ) (holderConjugate_p e)
        hf.1.enorm.restrict (measurable_id.enorm.pow_const (-(((n : ℝ) - e.α) + e.β))).aemeasurable
      simp only [Pi.mul_apply, id_eq] at hH
      have hpow : (fun x : Space n => (‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) ^ (e.P + 1)) =
          fun x => ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β) * (e.P + 1)) :=
        funext fun x => (ENNReal.rpow_mul _ _ _).symm
      rw [hpow, PDEResLib.lintegral_compl_ball_norm_rpow volume hexp1 hR0, hn_fin] at hH
      have hden : 0 < -((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) := by
        have h1 := hexp1; rw [hn_fin] at h1; linarith
      have hsplit : (n : ℝ) * R ^ ((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) /
          -((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) =
          ((n : ℝ) / -((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1))) *
            R ^ ((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) := by ring
      have heval : (ENNReal.ofReal ((n : ℝ) * R ^ ((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) /
          -((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1))) *
          volume (Metric.ball (0 : Space n) 1)) ^ (1 / (e.P + 1)) =
          C1 * ENNReal.ofReal (R ^ (-(e.b - e.γ))) := by
        rw [hsplit, ENNReal.ofReal_mul (by positivity), mul_right_comm,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR0 _),
          ← Real.rpow_mul hR0.le]
        refine congrArg (C1 * ·) (congrArg ENNReal.ofReal (congrArg (R ^ ·) ?_))
        have ha : e.a = (n : ℝ) / (e.P + 1) := rfl
        have hsum : (e.a - e.β) + (e.b - e.γ) = (n : ℝ) - e.α := (Riesz.steinWeiss e.admissible).sumAB
        have h1 : ((n : ℝ) + -(((n : ℝ) - e.α) + e.β) * (e.P + 1)) * (1 / (e.P + 1)) =
            e.a - ((n : ℝ) - e.α) - e.β := by
          rw [ha, add_mul, neg_mul, neg_mul, mul_assoc, mul_one_div_cancel hpc.ne', mul_one,
            mul_one_div]
          ring
        rw [h1]; linarith
      have hf_le : (∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ, ‖f x‖ₑ ^ e.p) ^ (1 / e.p) ≤
          eLpNorm f (ENNReal.ofReal e.p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (p_pos e).le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      rw [heval] at hH
      exact hH.trans (mul_le_mul' hf_le le_rfl)
    have hH2 : (∫⁻ y in Metric.closedBall (0 : Space n) 1, ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ)) ≤
        eLpNorm g (ENNReal.ofReal e.r) volume * C2 := by
      have hcb_ae : (Metric.closedBall (0 : Space n) 1 : Set (Space n)) =ᵐ[volume]
          Metric.ball (0 : Space n) 1 := by
        rw [ae_eq_set]
        have hs : Metric.closedBall (0 : Space n) 1 \ Metric.ball (0 : Space n) 1 =
            Metric.sphere (0 : Space n) 1 := Metric.closedBall_sdiff_ball
        rw [hs, Measure.addHaar_sphere, Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall,
          measure_empty]
        exact ⟨rfl, rfl⟩
      rw [setLIntegral_congr hcb_ae]
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (Metric.ball (0 : Space n) 1)) (holderConjugate_r e)
        hg.1.enorm.restrict (measurable_id.enorm.pow_const (-e.γ)).aemeasurable
      simp only [Pi.mul_apply, id_eq] at hH
      have hpow : (fun y : Space n => (‖y‖ₑ ^ (-e.γ)) ^ (e.Q + 1)) =
          fun y => ‖y‖ₑ ^ (-e.γ * (e.Q + 1)) := funext fun y => (ENNReal.rpow_mul _ _ _).symm
      rw [hpow, PDEResLib.lintegral_ball_norm_rpow volume hexp2 zero_lt_one, hn_fin] at hH
      have hg_le : (∫⁻ y in Metric.ball (0 : Space n) 1, ‖g y‖ₑ ^ e.r) ^ (1 / e.r) ≤
          eLpNorm g (ENNReal.ofReal e.r) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_r_ne_zero e) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (r_pos e).le]
        exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
      exact hH.trans (mul_le_mul' hg_le le_rfl)
    calc ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
          (∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ,
            ‖f x‖ₑ * ‖x‖ₑ ^ (-(((n : ℝ) - e.α) + e.β))) *
          (∫⁻ y in Metric.closedBall (0 : Space n) 1, ‖g y‖ₑ * ‖y‖ₑ ^ (-e.γ))
        ≤ ENNReal.ofReal (2 ^ ((n : ℝ) - e.α)) *
            (eLpNorm f (ENNReal.ofReal e.p) volume * (C1 * ENNReal.ofReal (R ^ (-(e.b - e.γ))))) *
            (eLpNorm g (ENNReal.ofReal e.r) volume * C2) := by gcongr
      _ = K_enn * ENNReal.ofReal (R ^ (-(e.b - e.γ))) *
            eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume := by
          dsimp only [K_enn]; ring
  have htop : K_enn * ENNReal.ofReal (R ^ (-(e.b - e.γ))) *
      eLpNorm f (ENNReal.ofReal e.p) volume * eLpNorm g (ENNReal.ofReal e.r) volume ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK_lt ENNReal.ofReal_lt_top) hf.2) hg.2).ne
  have hreal := ENNReal.toReal_mono htop hle_enn
  rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR0.le _),
    eLpNorm_toReal_eq (p_pos e) hf, eLpNorm_toReal_eq (r_pos e) hg] at hreal
  calc |e.pairing (f₃, g₁)|
      ≤ K_enn.toReal * R ^ (-(e.b - e.γ)) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := hreal
    _ ≤ (K_enn.toReal + 1) * R ^ (-(e.b - e.γ)) *
          (∫ x, |f x| ^ e.p) ^ (1 / e.p) * (∫ y, |g y| ^ e.r) ^ (1 / e.r) := by
        have h1 : 0 ≤ R ^ (-(e.b - e.γ)) := Real.rpow_nonneg hR0.le _
        have h2 : 0 ≤ (∫ x, |f x| ^ e.p) ^ (1 / e.p) :=
          Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
        have h3 : 0 ≤ (∫ y, |g y| ^ e.r) ^ (1 / e.r) :=
          Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
        gcongr; linarith

/-- Elementary strict split factor: for `b ∈ [0, 1]`,
`(1/2)^{1/p} (b^{1/r} + (1 - b)^{1/r}) ≤ 2^{1 - 1/p - 1/r} < 1`. -/
lemma same_side_split_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 / 2 : ℝ) ^ (1 / e.p) * (b ^ (1 / e.r) + (1 - b) ^ (1 / e.r)) ≤
      (2 : ℝ) ^ (1 - 1 / e.p - 1 / e.r) := by
  have hr := r_pos e
  have hrc := rConj_pos e
  have hconj := holderConjugate_r e
  let u : Fin 2 → ℝ := ![b ^ (1 / e.r), (1 - b) ^ (1 / e.r)]
  let v : Fin 2 → ℝ := ![1, 1]
  have hH := Real.inner_le_Lp_mul_Lq Finset.univ u v hconj
  have hsum_lhs : ∑ i : Fin 2, u i * v i = b ^ (1 / e.r) + (1 - b) ^ (1 / e.r) := by
    simp [Fin.sum_univ_two, u, v]
  have hsum_u : ∑ i : Fin 2, |u i| ^ e.r = 1 := by
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_nonneg (Real.rpow_nonneg hb0 _), abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hb1) _),
      ← Real.rpow_mul hb0, ← Real.rpow_mul (sub_nonneg.mpr hb1), one_div_mul_cancel hr.ne',
      Real.rpow_one]
    ring
  have hsum_v : ∑ i : Fin 2, |v i| ^ (e.Q + 1) = 2 := by
    simp [Fin.sum_univ_two, v]; norm_num
  rw [hsum_lhs, hsum_u, hsum_v, Real.one_rpow, one_mul] at hH
  have hinv : 1 / (e.Q + 1) = 1 - 1 / e.r := by
    have := hconj.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  rw [hinv] at hH
  have h2pow : (1 / 2 : ℝ) ^ (1 / e.p) * (2 : ℝ) ^ (1 - 1 / e.r) =
      (2 : ℝ) ^ (1 - 1 / e.p - 1 / e.r) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc (1 / 2 : ℝ) ^ (1 / e.p) * (b ^ (1 / e.r) + (1 - b) ^ (1 / e.r))
      ≤ (1 / 2 : ℝ) ^ (1 / e.p) * (2 : ℝ) ^ (1 - 1 / e.r) :=
        mul_le_mul_of_nonneg_left hH (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (1 - 1 / e.p - 1 / e.r) := h2pow

lemma split_factor_lt_one : (2 : ℝ) ^ (1 - 1 / e.p - 1 / e.r) < 1 := by
  have hexp : 1 - 1 / e.p - 1 / e.r < 0 := by linarith [inv_p_add_inv_r_gt_one e]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp

/-- **Non-vanishing (`0 < ∫ |F|^p`)** for the Helly limit of any median-normalized radial
maximizing sequence. -/
theorem limit_nonvanishing {seq : ℕ → Pair n} {F : Space n → ℝ}
    (hunit : ∀ k, e.unitPair (seq k))
    (hrad1 : ∀ k, RadialAntitonePos (seq k).1)
    (hmed : ∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |(seq k).1 x| ^ e.p) = 1 / 2)
    (hpair : Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e)))
    (hF_lim : ∀ x ≠ 0, Tendsto (fun k => (seq k).1 x) atTop (𝓝 (F x)))
    (hF_mem : MemLp F (ENNReal.ofReal e.p) volume) :
    0 < ∫ x, |F x| ^ e.p := by
  have hp := p_pos e
  have hr := r_pos e
  have hnonneg : 0 ≤ ∫ x, |F x| ^ e.p :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  by_contra hnot
  have hF0_int : (∫ x, |F x| ^ e.p) = 0 := le_antisymm (not_lt.mp hnot) hnonneg
  have hF_int : Integrable (fun x => |F x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
      hF_mem.integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
  have hF_ae0 : ∀ᵐ x ∂volume, F x = 0 := by
    have hpow0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hF_int).mp hF0_int
    filter_upwards [hpow0] with x hx
    have h0 : |F x| = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) e.p).ne' hx
    exact abs_eq_zero.mp h0
  -- Choose separated radii 0 < d < 1/2 and R > 2 making cross terms < (1/5)(1 - θ) C_♯
  set θ := (2 : ℝ) ^ (1 - 1 / e.p - 1 / e.r)
  have hθ_lt : θ < 1 := split_factor_lt_one e
  have hC : 0 < sharpConst e := sharpConst_pos e
  set δ := (1 - θ) * sharpConst e / 5
  have hδ : 0 < δ := by have : 0 < 1 - θ := sub_pos.mpr hθ_lt; positivity
  obtain ⟨K₁, hK₁, hcross1⟩ := cross_inner_outer_le e
  obtain ⟨K₂, hK₂, hcross2⟩ := cross_outer_inner_le e
  have hA : 0 < e.a - e.β := A_pos e
  have hB : 0 < e.b - e.γ := B_pos e
  set d := min (1 / 4 : ℝ) ((δ / (2 * K₁)) ^ (1 / (e.a - e.β)))
  have hd0 : 0 < d := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hd_half : d < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hd_small : K₁ * d ^ (e.a - e.β) ≤ δ / 2 := by
    have h1 : d ≤ (δ / (2 * K₁)) ^ (1 / (e.a - e.β)) := min_le_right _ _
    have h2 : d ^ (e.a - e.β) ≤ δ / (2 * K₁) := by
      calc d ^ (e.a - e.β) ≤ ((δ / (2 * K₁)) ^ (1 / (e.a - e.β))) ^ (e.a - e.β) :=
            Real.rpow_le_rpow hd0.le h1 hA.le
        _ = δ / (2 * K₁) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hA.ne', Real.rpow_one]
    calc K₁ * d ^ (e.a - e.β) ≤ K₁ * (δ / (2 * K₁)) := mul_le_mul_of_nonneg_left h2 hK₁.le
      _ = δ / 2 := by field_simp [hK₁.ne']
  set R := max (3 : ℝ) ((2 * K₂ / δ) ^ (1 / (e.b - e.γ)))
  have hR2 : 2 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR0 : 0 < R := by linarith
  have hR_small : K₂ * R ^ (-(e.b - e.γ)) ≤ δ / 2 := by
    have h1 : (2 * K₂ / δ) ^ (1 / (e.b - e.γ)) ≤ R := le_max_right _ _
    have h2 : 2 * K₂ / δ ≤ R ^ (e.b - e.γ) := by
      calc 2 * K₂ / δ = ((2 * K₂ / δ) ^ (1 / (e.b - e.γ))) ^ (e.b - e.γ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hB.ne', Real.rpow_one]
        _ ≤ R ^ (e.b - e.γ) := Real.rpow_le_rpow (by positivity) h1 hB.le
    rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv]
    have h3 : K₂ ≤ (δ / 2) * R ^ (e.b - e.γ) := by
      have := (div_le_iff₀ hδ).mp h2
      linarith
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hR0 _)).mpr h3
  -- Middle annulus S₂ = closedBall 0 R \ ball 0 d: f_k → 0 strongly in L^p on S₂
  let S₁ : Set (Space n) := Metric.ball 0 d
  let S₂ : Set (Space n) := Metric.closedBall 0 R \ Metric.ball 0 d
  let S₃ : Set (Space n) := (Metric.closedBall 0 R)ᶜ
  let T₁ : Set (Space n) := Metric.closedBall 0 1
  let T₂ : Set (Space n) := (Metric.closedBall 0 1)ᶜ
  have hS₁ : MeasurableSet S₁ := measurableSet_ball
  have hS₂ : MeasurableSet S₂ := measurableSet_closedBall.diff measurableSet_ball
  have hS₃ : MeasurableSet S₃ := measurableSet_closedBall.compl
  have hT₁ : MeasurableSet T₁ := measurableSet_closedBall
  have hT₂ : MeasurableSet T₂ := measurableSet_closedBall.compl
  have hmid_zero : Tendsto (fun k => ∫ x, |S₂.indicator (seq k).1 x| ^ e.p) atTop (𝓝 0) := by
    let M_ann : ℝ := 1 / (volume.real (Metric.ball (0 : Space n) 1) * d ^ n)
    have hM_ann : 0 ≤ M_ann := by
      have := volume_real_ball_one_pos e; positivity
    have hdom_int : Integrable (S₂.indicator (fun _ : Space n => M_ann)) volume :=
      (integrable_indicator_iff hS₂).mpr (integrableOn_const
        ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne)
    have hzero_int : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (S₂.indicator (fun _ => M_ann))
      (fun k => ?_) hdom_int (fun k => ae_of_all _ fun x => ?_) ?_
    · have hm := ((hunit k).1.indicator hS₂).integrable_norm_rpow (ofReal_p_ne_zero e)
        ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
        hm.aestronglyMeasurable
    · by_cases hx : x ∈ S₂
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_of_nonneg ((hrad1 k).1 x)]
        have hxd : d ≤ ‖x‖ := by
          have : x ∉ Metric.ball (0 : Space n) d := hx.2
          simpa [Metric.mem_ball, dist_zero_right] using this
        have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd0 hxd)
        have hdec := radial_pointwise_decay e (p_pos e) zero_le_one (hunit k).1 (hrad1 k)
          (hunit k).2.2.1.le hx0
        have hpow_le : (seq k).1 x ^ e.p ≤
            1 / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n) := by
          calc (seq k).1 x ^ e.p
              ≤ ((1 / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n)) ^ (1 / e.p)) ^ e.p :=
                Real.rpow_le_rpow ((hrad1 k).1 x) hdec (p_pos e).le
            _ = 1 / (volume.real (Metric.ball (0 : Space n) 1) * ‖x‖ ^ n) := by
                rw [← Real.rpow_mul (by have := volume_real_ball_one_pos e; positivity),
                  one_div_mul_cancel (p_pos e).ne', Real.rpow_one]
        refine hpow_le.trans ?_
        dsimp only [M_ann]
        have hv := volume_real_ball_one_pos e
        exact one_div_le_one_div_of_le (mul_pos hv (pow_pos hd0 n))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le hxd n) hv.le)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero,
          Real.zero_rpow (p_pos e).ne', norm_zero]
    · filter_upwards [ae_ne_zero e, hF_ae0] with x hx0 hFx0
      by_cases hx : x ∈ S₂
      · simp only [Set.indicator_of_mem hx]
        have hl := ((hF_lim x hx0).abs.rpow_const (p := e.p) (Or.inr (p_pos e).le))
        simpa [hFx0, Real.zero_rpow (p_pos e).ne'] using hl
      · simp only [Set.indicator_of_notMem hx, abs_zero, Real.zero_rpow (p_pos e).ne']
        exact tendsto_const_nhds
  have hmid_norm_zero : Tendsto (fun k => sharpConst e * (∫ x, |S₂.indicator (seq k).1 x| ^ e.p) ^
      (1 / e.p)) atTop (𝓝 0) := by
    have h1 := hmid_zero.rpow_const (p := 1 / e.p) (Or.inr (by positivity))
    rw [Real.zero_rpow (one_div_ne_zero (p_pos e).ne')] at h1
    simpa only [mul_zero] using h1.const_mul (sharpConst e)
  -- Take k large so e.pairing (seq k) > sharpConst e - δ and middle term < δ
  have hev1 : ∀ᶠ k in atTop, sharpConst e - δ < e.pairing (seq k) :=
    hpair.eventually (Ioi_mem_nhds (by linarith))
  have hev2 : ∀ᶠ k in atTop, sharpConst e * (∫ x, |S₂.indicator (seq k).1 x| ^ e.p) ^ (1 / e.p) < δ :=
    hmid_norm_zero.eventually (Iio_mem_nhds hδ)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  -- Decompose seq k into pieces
  let f₁ := S₁.indicator (seq k).1
  let f₂ := S₂.indicator (seq k).1
  let f₃ := S₃.indicator (seq k).1
  let g₁ := T₁.indicator (seq k).2
  let g₂ := T₂.indicator (seq k).2
  have hf₁ : MemLp f₁ (ENNReal.ofReal e.p) volume := (hunit k).1.indicator hS₁
  have hf₂ : MemLp f₂ (ENNReal.ofReal e.p) volume := (hunit k).1.indicator hS₂
  have hf₃ : MemLp f₃ (ENNReal.ofReal e.p) volume := (hunit k).1.indicator hS₃
  have hg₁ : MemLp g₁ (ENNReal.ofReal e.r) volume := (hunit k).2.1.indicator hT₁
  have hg₂ : MemLp g₂ (ENNReal.ofReal e.r) volume := (hunit k).2.1.indicator hT₂
  have hf_sum : (seq k).1 = fun x => (f₁ x + f₂ x) + f₃ x := by
    funext x
    by_cases h1 : x ∈ S₁
    · have h2 : x ∉ S₂ := fun h => h.2 h1
      have h3 : x ∉ S₃ := fun h => h (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith : d ≤ R) h1))
      simp [f₁, f₂, f₃, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
    · by_cases h3 : x ∈ S₃
      · have h2 : x ∉ S₂ := fun h => h3 h.1
        simp [f₁, f₂, f₃, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h3]
      · have h2 : x ∈ S₂ := ⟨by simpa [S₃] using h3, h1⟩
        simp [f₁, f₂, f₃, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem h3]
  have hg_sum : (seq k).2 = fun y => g₁ y + g₂ y := by
    funext y
    dsimp only [g₁, g₂, T₂]
    by_cases h1 : y ∈ T₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (show y ∉ T₁ᶜ from not_not.mpr h1), add_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem (show y ∈ T₁ᶜ from h1), zero_add]
  have hexpand : e.pairing (seq k) =
      e.pairing (f₁, g₁) + e.pairing (f₁, g₂) + e.pairing (f₂, (seq k).2) +
      e.pairing (f₃, g₁) + e.pairing (f₃, g₂) := by
    have hf₁₂ : MemLp (fun x => f₁ x + f₂ x) (ENNReal.ofReal e.p) volume := hf₁.add hf₂
    conv_lhs => rw [show seq k = ((seq k).1, (seq k).2) from rfl, hf_sum]
    rw [pairing_add_left e hf₁₂ hf₃ (hunit k).2.1,
      pairing_add_left e hf₁ hf₂ (hunit k).2.1]
    conv_lhs => rw [hg_sum]
    rw [pairing_add_right e hf₁ hg₁ hg₂, pairing_add_right e hf₃ hg₁ hg₂]
    have heq2 : e.pairing (f₂, fun y => g₁ y + g₂ y) = e.pairing (f₂, (seq k).2) := by
      rw [← hg_sum]
    rw [heq2]; ring
  -- Mass bounds for f₁, f₃, g₁, g₂
  have hf_int_all : Integrable (fun x => |(seq k).1 x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
      (hunit k).1.integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
  have hg_int_all : Integrable (fun y => |(seq k).2 y| ^ e.r) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (r_pos e).le] using
      (hunit k).2.1.integrable_norm_rpow (ofReal_r_ne_zero e) ENNReal.ofReal_ne_top
  have hf₁_mass : (∫ x, |f₁ x| ^ e.p) ≤ 1 / 2 := by
    have heq : (fun x => |f₁ x| ^ e.p) = S₁.indicator (fun x => |(seq k).1 x| ^ e.p) := by
      funext x; by_cases hx : x ∈ S₁ <;> simp [f₁, hx, Real.zero_rpow (p_pos e).ne']
    rw [heq, integral_indicator hS₁, ← hmed k]
    refine setIntegral_mono_set hf_int_all.integrableOn
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    exact Eventually.of_forall fun x hx =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : d ≤ 1) hx)
  have hf₃_mass : (∫ x, |f₃ x| ^ e.p) ≤ 1 / 2 := by
    have heq : (fun x => |f₃ x| ^ e.p) = S₃.indicator (fun x => |(seq k).1 x| ^ e.p) := by
      funext x; by_cases hx : x ∈ S₃ <;> simp [f₃, hx, Real.zero_rpow (p_pos e).ne']
    have hcomp_eq : (∫ x in T₂, |(seq k).1 x| ^ e.p) = 1 / 2 := by
      have hsum := integral_add_compl hT₁ hf_int_all
      rw [hmed k, (hunit k).2.2.1] at hsum
      linarith
    rw [heq, integral_indicator hS₃, ← hcomp_eq]
    refine setIntegral_mono_set hf_int_all.integrableOn
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
    exact Eventually.of_forall fun x hx => fun h => hx (Metric.closedBall_subset_closedBall (by linarith) h)
  set bk := ∫ y, |g₁ y| ^ e.r
  have hbk0 : 0 ≤ bk := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hbk_compl : (∫ y, |g₂ y| ^ e.r) = 1 - bk := by
    have heq1 : (fun y => |g₁ y| ^ e.r) = T₁.indicator (fun y => |(seq k).2 y| ^ e.r) := by
      funext y; by_cases hy : y ∈ T₁ <;> simp [g₁, hy, Real.zero_rpow (r_pos e).ne']
    have heq2 : (fun y => |g₂ y| ^ e.r) = T₂.indicator (fun y => |(seq k).2 y| ^ e.r) := by
      funext y; by_cases hy : y ∈ T₂ <;> simp [g₂, hy, Real.zero_rpow (r_pos e).ne']
    have hsum := integral_add_compl hT₁ hg_int_all
    rw [(hunit k).2.2.2] at hsum
    dsimp only [bk]
    rw [heq1, heq2, integral_indicator hT₁, integral_indicator hT₂]
    linarith
  have hbk1 : bk ≤ 1 := by
    have hnn : 0 ≤ ∫ y, |g₂ y| ^ e.r := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    linarith
  -- Bound each of the 5 terms
  have ht_same : e.pairing (f₁, g₁) + e.pairing (f₃, g₂) ≤ θ * sharpConst e := by
    have hb1 := (le_abs_self _).trans (abs_pairing_le_sharpConst e hf₁ hg₁)
    have hb2 := (le_abs_self _).trans (abs_pairing_le_sharpConst e hf₃ hg₂)
    have h1p : (∫ x, |f₁ x| ^ e.p) ^ (1 / e.p) ≤ (1 / 2 : ℝ) ^ (1 / e.p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hf₁_mass
        (by positivity)
    have h3p : (∫ x, |f₃ x| ^ e.p) ^ (1 / e.p) ≤ (1 / 2 : ℝ) ^ (1 / e.p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hf₃_mass
        (by positivity)
    have hstep1 : e.pairing (f₁, g₁) ≤ sharpConst e * (1 / 2 : ℝ) ^ (1 / e.p) * bk ^ (1 / e.r) := by
      refine hb1.trans ?_
      have := Real.rpow_nonneg hbk0 (1 / e.r)
      gcongr
    have hstep2 : e.pairing (f₃, g₂) ≤
        sharpConst e * (1 / 2 : ℝ) ^ (1 / e.p) * (1 - bk) ^ (1 / e.r) := by
      rw [hbk_compl] at hb2
      refine hb2.trans ?_
      have := Real.rpow_nonneg (sub_nonneg.mpr hbk1) (1 / e.r)
      gcongr
    calc e.pairing (f₁, g₁) + e.pairing (f₃, g₂)
        ≤ sharpConst e * ((1 / 2 : ℝ) ^ (1 / e.p) * (bk ^ (1 / e.r) + (1 - bk) ^ (1 / e.r))) := by
          linarith
      _ ≤ sharpConst e * θ := mul_le_mul_of_nonneg_left (same_side_split_le e hbk0 hbk1) hC.le
      _ = θ * sharpConst e := mul_comm _ _
  have ht_cross1 : e.pairing (f₁, g₂) ≤ δ / 2 := by
    have hb := (le_abs_self _).trans (hcross1 hd0 hd_half (hunit k).1 (hunit k).2.1)
    rw [(hunit k).2.2.1, (hunit k).2.2.2, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hb
    exact hb.trans hd_small
  have ht_cross2 : e.pairing (f₃, g₁) ≤ δ / 2 := by
    have hb := (le_abs_self _).trans (hcross2 hR2 (hunit k).1 (hunit k).2.1)
    rw [(hunit k).2.2.1, (hunit k).2.2.2, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hb
    exact hb.trans hR_small
  have ht_mid : e.pairing (f₂, (seq k).2) < δ := by
    have hb := (le_abs_self _).trans (abs_pairing_le_sharpConst e hf₂ (hunit k).2.1)
    rw [(hunit k).2.2.2, Real.one_rpow, mul_one] at hb
    exact hb.trans_lt hk2
  have hδ_def : 5 * δ = (1 - θ) * sharpConst e := by dsimp [δ]; ring
  linarith [hδ_def, hδ, hexpand, ht_same, ht_cross1, ht_cross2, ht_mid, hk1]

end HellyAndNonVanishing

/-! ## Section 4: Brezis–Lieb splitting, weak cross-terms, strong convergence, tightness & attainment -/

section Attainment

variable {n : ℕ} (e : Exponents n)

/-- Weak convergence to zero against any fixed dual test function `h ∈ L^q` for a bounded
`L^p` sequence converging to zero a.e., proved in 20 lines via `IntegralEpsilonDomination`
and Young's inequality (no `L^p` reflexivity needed). -/
theorem tendsto_integral_mul_zero_of_ae_zero {p q M : ℝ} (hpq : p.HolderConjugate q)
    {u : ℕ → Space n → ℝ} {h : Space n → ℝ}
    (hu : ∀ k, MemLp (u k) (ENNReal.ofReal p) volume)
    (hM : ∀ k, (∫ x, |u k x| ^ p) ≤ M)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun k => u k x) atTop (𝓝 0))
    (hh : MemLp h (ENNReal.ofReal q) volume) :
    Tendsto (fun k => ∫ x, u k x * h x) atTop (𝓝 0) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hpq_enn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ENNReal.HolderConjugate.of_toReal (by
      simpa only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le] using hpq)
  have hint_prod : ∀ k, Integrable (fun x => |u k x * h x|) volume :=
    fun k => ((hu k).integrable_mul hh).abs
  have hint_u : ∀ k, Integrable (fun x => |u k x| ^ p) volume := fun k => by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      (hu k).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
  have hint_h : Integrable (fun x => |h x| ^ q) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hh.integrable_norm_rpow hq_ne ENNReal.ofReal_ne_top
  have habs : Tendsto (fun k => ∫ x, |u k x * h x|) atTop (𝓝 0) := by
    refine D5.S3.Topology.Measures.IntegralEpsilonDomination.tendsto_integral_of_epsilon_domination
      volume (fun k x => |u k x * h x|) M hint_prod ?_ (fun _ _ => abs_nonneg _) ?_
    · filter_upwards [hae] with x hx
      simpa only [zero_mul, abs_zero] using (hx.mul_const (h x)).abs
    · intro ε hε
      let t : ℝ := (ε * p) ^ (1 / p)
      have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hp0) _
      let Cε : ℝ := (t⁻¹) ^ q / q
      refine ⟨fun k x => |u k x| ^ p, fun x => Cε * |h x| ^ q,
        hint_u, hint_h.const_mul Cε,
        fun _ _ => Real.rpow_nonneg (abs_nonneg _) _,
        fun _ => mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
        hM, fun k x => ?_⟩
      have hyoung := Real.young_inequality_of_nonneg (mul_nonneg ht.le (abs_nonneg (u k x)))
        (mul_nonneg (inv_pos.mpr ht).le (abs_nonneg (h x))) hpq
      have hlhs : (t * |u k x|) * (t⁻¹ * |h x|) = |u k x * h x| := by
        rw [abs_mul]; field_simp [ht.ne']
      have hrhs1 : (t * |u k x|) ^ p / p = ε * |u k x| ^ p := by
        rw [Real.mul_rpow ht.le (abs_nonneg _), ← Real.rpow_mul (mul_pos hε hp0).le,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        field_simp [hp0.ne']
      have hrhs2 : (t⁻¹ * |h x|) ^ q / q = Cε * |h x| ^ q := by
        rw [Real.mul_rpow (inv_pos.mpr ht).le (abs_nonneg _)]; dsimp only [Cε]; ring
      linarith [hyoung, hlhs, hrhs1, hrhs2]
  exact squeeze_zero_norm (fun k => by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => u k x * h x)) habs

/-- **Strict two-component Hölder inequality** for `1/p + 1/r > 1`:
if `a ∈ (0, 1]`, `b ∈ [0, 1]`, and `1 ≤ a^{1/p} b^{1/r} + (1 - a)^{1/p} (1 - b)^{1/r}`,
then `a = 1 ∧ b = 1`. -/
theorem two_component_strict_holder {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hineq : 1 ≤ a ^ (1 / e.p) * b ^ (1 / e.r) + (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r)) :
    a = 1 ∧ b = 1 := by
  have hp := p_pos e
  have hr := r_pos e
  have hpc := pConj_pos e
  have hconj := holderConjugate_p e
  have hq0 : 1 < (e.P + 1) / e.r := pConj_div_r_gt_one e
  -- First show b = 1
  have hb_eq : b = 1 := by
    by_contra hne
    have hblt : b < 1 := lt_of_le_of_ne hb1 hne
    rcases eq_or_lt_of_le hb0 with rfl | hbpos
    · rw [Real.zero_rpow (one_div_ne_zero hr.ne'), mul_zero, zero_add, sub_zero,
        Real.one_rpow, mul_one] at hineq
      have hlt : (1 - a) ^ (1 / e.p) < 1 :=
        Real.rpow_lt_one (sub_nonneg.mpr ha1) (by linarith) (by positivity)
      linarith
    · -- 0 < b < 1: apply 2-term Hölder (p, p') and strictness of t^{p'/r} < t
      let u : Fin 2 → ℝ := ![a ^ (1 / e.p), (1 - a) ^ (1 / e.p)]
      let v : Fin 2 → ℝ := ![b ^ (1 / e.r), (1 - b) ^ (1 / e.r)]
      have hH := Real.inner_le_Lp_mul_Lq Finset.univ u v hconj
      have hsum_lhs : ∑ i : Fin 2, u i * v i =
          a ^ (1 / e.p) * b ^ (1 / e.r) + (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r) := by
        simp [Fin.sum_univ_two, u, v]
      have hsum_u : ∑ i : Fin 2, |u i| ^ e.p = 1 := by
        simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one,
          abs_of_nonneg (Real.rpow_nonneg ha0.le _),
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ha1) _),
          ← Real.rpow_mul ha0.le, ← Real.rpow_mul (sub_nonneg.mpr ha1),
          one_div_mul_cancel hp.ne', Real.rpow_one]
        ring
      have hsum_v : ∑ i : Fin 2, |v i| ^ (e.P + 1) =
          b ^ ((e.P + 1) / e.r) + (1 - b) ^ ((e.P + 1) / e.r) := by
        simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          abs_of_nonneg (Real.rpow_nonneg hbpos.le _),
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hb1) _),
          ← Real.rpow_mul hbpos.le, ← Real.rpow_mul (sub_nonneg.mpr hb1), one_div_mul_eq_div]
      rw [hsum_lhs, hsum_u, hsum_v, Real.one_rpow, one_mul] at hH
      have h1 : b ^ ((e.P + 1) / e.r) < b := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hbpos hblt hq0
      have h2 : (1 - b) ^ ((e.P + 1) / e.r) < 1 - b := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hblt) (by linarith) hq0
      have hsum_lt : b ^ ((e.P + 1) / e.r) + (1 - b) ^ ((e.P + 1) / e.r) < 1 := by linarith
      have hpow_lt : (b ^ ((e.P + 1) / e.r) + (1 - b) ^ ((e.P + 1) / e.r)) ^ (1 / (e.P + 1)) < 1 :=
        Real.rpow_lt_one (add_nonneg (Real.rpow_nonneg hbpos.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr hb1) _)) hsum_lt (by positivity)
      linarith
  -- Plug b = 1 back in to get a = 1
  rw [hb_eq, Real.one_rpow, mul_one, sub_self, Real.zero_rpow (one_div_ne_zero hr.ne'),
    mul_zero, add_zero] at hineq
  have ha_eq : a = 1 := by
    by_contra hne
    have halt : a < 1 := lt_of_le_of_ne ha1 hne
    have hlt : a ^ (1 / e.p) < 1 := Real.rpow_lt_one ha0.le halt (by positivity)
    linarith
  exact ⟨ha_eq, hb_eq⟩

/-- **Strong compactness and attainment for every median-normalized radial maximizing sequence**
(Lieb 1983 compactness principle): every such sequence has a subsequence converging strongly
in `L^p × L^r` to a nonnegative, radially nonincreasing, median-normalized extremizer `(F, G)`
attaining `sharpConst e`. -/
theorem radial_maximizing_seq_compact {seq : ℕ → Pair n}
    (hunit : ∀ k, e.unitPair (seq k))
    (hrad1 : ∀ k, RadialAntitonePos (seq k).1)
    (hrad2 : ∀ k, RadialAntitonePos (seq k).2)
    (hmed : ∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |(seq k).1 x| ^ e.p) = 1 / 2)
    (hpair : Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e))) :
    ∃ (φ : ℕ → ℕ) (F : Pair n),
      StrictMono φ ∧
      e.extremal F ∧
      e.pairing F = sharpConst e ∧
      RadialAntitonePos F.1 ∧
      RadialAntitonePos F.2 ∧
      (∫ x in Metric.closedBall (0 : Space n) 1, |F.1 x| ^ e.p) = 1 / 2 ∧
      Tendsto (fun k => ∫ x, |(seq (φ k)).1 x - F.1 x| ^ e.p) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ y, |(seq (φ k)).2 y - F.2 y| ^ e.r) atTop (𝓝 0) := by
  have hp := p_pos e
  have hr := r_pos e
  obtain ⟨φ, F, G, hφ, hF_rad, hG_rad, hF_lim, hG_lim⟩ :=
    radial_helly_selection_pair e hunit hrad1 hrad2
  let fk : ℕ → Space n → ℝ := fun k => (seq (φ k)).1
  let gk : ℕ → Space n → ℝ := fun k => (seq (φ k)).2
  have hunit' : ∀ k, e.unitPair (fk k, gk k) := fun k => hunit (φ k)
  have hpair' : Tendsto (fun k => e.pairing (fk k, gk k)) atTop (𝓝 (sharpConst e)) :=
    hpair.comp hφ.tendsto_atTop
  have hfk_M : ∀ k, (∫⁻ x, ‖fk k x‖ₑ ^ e.p) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro k
    have h1 := eLpNorm_eq_ofReal_rpow (p_pos e) (hunit' k).1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (p_pos e).le, (hunit' k).2.2.1, Real.one_rpow, ENNReal.ofReal_one] at h1
    have h2 : (∫⁻ x, ‖fk k x‖ₑ ^ e.p) = 1 := by
      calc (∫⁻ x, ‖fk k x‖ₑ ^ e.p) = ((∫⁻ x, ‖fk k x‖ₑ ^ e.p) ^ (1 / e.p)) ^ e.p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (p_pos e).ne', ENNReal.rpow_one]
        _ = 1 ^ e.p := by rw [h1]
        _ = 1 := ENNReal.one_rpow _
    simp [h2]
  have hgk_M : ∀ k, (∫⁻ y, ‖gk k y‖ₑ ^ e.r) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro k
    have h1 := eLpNorm_eq_ofReal_rpow (r_pos e) (hunit' k).2.1
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_r_ne_zero e) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (r_pos e).le, (hunit' k).2.2.2, Real.one_rpow, ENNReal.ofReal_one] at h1
    have h2 : (∫⁻ y, ‖gk k y‖ₑ ^ e.r) = 1 := by
      calc (∫⁻ y, ‖gk k y‖ₑ ^ e.r) = ((∫⁻ y, ‖gk k y‖ₑ ^ e.r) ^ (1 / e.r)) ^ e.r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (r_pos e).ne', ENNReal.rpow_one]
        _ = 1 ^ e.r := by rw [h1]
        _ = 1 := ENNReal.one_rpow _
    simp [h2]
  have hF_ae : ∀ᵐ x ∂volume, Tendsto (fun k => fk k x) atTop (𝓝 (F x)) :=
    (ae_ne_zero e).mono fun x hx => hF_lim x hx
  have hG_ae : ∀ᵐ y ∂volume, Tendsto (fun k => gk k y) atTop (𝓝 (G y)) :=
    (ae_ne_zero e).mono fun y hy => hG_lim y hy
  -- Apply Brezis–Lieb from `Scout2.LiebExistence` to both components!
  obtain ⟨hF_meas, hF_mass_enn, _, _, _, hBL_F⟩ :=
    D5.S3.Topology.Measures.BrezisLiebPowerDefect.brezis_lieb_power_defect
      volume e.p (p_pos e) 1 fk F (fun k => (hunit' k).1.1) hF_ae hfk_M
  obtain ⟨hG_meas, hG_mass_enn, _, _, _, hBL_G⟩ :=
    D5.S3.Topology.Measures.BrezisLiebPowerDefect.brezis_lieb_power_defect
      volume e.r (r_pos e) 1 gk G (fun k => (hunit' k).2.1.1) hG_ae hgk_M
  have hF_mem : MemLp F (ENNReal.ofReal e.p) volume := by
    refine ⟨hF_meas, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ofReal_p_ne_zero e)
      ENNReal.ofReal_ne_top).2 ?_⟩
    simpa only [ENNReal.toReal_ofReal (p_pos e).le] using hF_mass_enn.trans_lt ENNReal.coe_lt_top
  have hG_mem : MemLp G (ENNReal.ofReal e.r) volume := by
    refine ⟨hG_meas, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ofReal_r_ne_zero e)
      ENNReal.ofReal_ne_top).2 ?_⟩
    simpa only [ENNReal.toReal_ofReal (r_pos e).le] using hG_mass_enn.trans_lt ENNReal.coe_lt_top
  set a := ∫ x, |F x| ^ e.p
  set b := ∫ y, |G y| ^ e.r
  have ha1 : a ≤ 1 := by
    have heq := eLpNorm_eq_ofReal_rpow (p_pos e) hF_mem
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (p_pos e).le] at heq
    have hle : ENNReal.ofReal (a ^ (1 / e.p)) ≤ 1 := by
      rw [← heq]
      calc (∫⁻ x, ‖F x‖ₑ ^ e.p) ^ (1 / e.p) ≤ (1 : ℝ≥0∞) ^ (1 / e.p) :=
            ENNReal.rpow_le_rpow (by simpa using hF_mass_enn) (by positivity)
        _ = 1 := ENNReal.one_rpow _
    have hreal : a ^ (1 / e.p) ≤ 1 := by
      rw [← ENNReal.ofReal_one] at hle
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
    have ha0' : 0 ≤ a := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc a = (a ^ (1 / e.p)) ^ e.p := by
          rw [← Real.rpow_mul ha0', one_div_mul_cancel (p_pos e).ne', Real.rpow_one]
      _ ≤ 1 ^ e.p := Real.rpow_le_rpow (Real.rpow_nonneg ha0' _) hreal (p_pos e).le
      _ = 1 := Real.one_rpow _
  have hb0 : 0 ≤ b := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hb1 : b ≤ 1 := by
    have heq := eLpNorm_eq_ofReal_rpow (r_pos e) hG_mem
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ofReal_r_ne_zero e) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (r_pos e).le] at heq
    have hle : ENNReal.ofReal (b ^ (1 / e.r)) ≤ 1 := by
      rw [← heq]
      calc (∫⁻ y, ‖G y‖ₑ ^ e.r) ^ (1 / e.r) ≤ (1 : ℝ≥0∞) ^ (1 / e.r) :=
            ENNReal.rpow_le_rpow (by simpa using hG_mass_enn) (by positivity)
        _ = 1 := ENNReal.one_rpow _
    have hreal : b ^ (1 / e.r) ≤ 1 := by
      rw [← ENNReal.ofReal_one] at hle
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
    calc b = (b ^ (1 / e.r)) ^ e.r := by
          rw [← Real.rpow_mul hb0, one_div_mul_cancel (r_pos e).ne', Real.rpow_one]
      _ ≤ 1 ^ e.r := Real.rpow_le_rpow (Real.rpow_nonneg hb0 _) hreal (r_pos e).le
      _ = 1 := Real.one_rpow _
  -- Non-vanishing gives a > 0
  have ha0 : 0 < a := limit_nonvanishing e hunit' (fun k => hrad1 (φ k))
    (fun k => hmed (φ k)) hpair' hF_lim hF_mem
  -- Remainder sequences u_k = f_k - F, v_k = g_k - G
  let uk : ℕ → Space n → ℝ := fun k x => fk k x - F x
  let vk : ℕ → Space n → ℝ := fun k y => gk k y - G y
  have huk_mem : ∀ k, MemLp (uk k) (ENNReal.ofReal e.p) volume := fun k => (hunit' k).1.sub hF_mem
  have hvk_mem : ∀ k, MemLp (vk k) (ENNReal.ofReal e.r) volume := fun k => (hunit' k).2.1.sub hG_mem
  have huk_lim : Tendsto (fun k => ∫ x, |uk k x| ^ e.p) atTop (𝓝 (1 - a)) := by
    have h1 : ∀ k, (∫ x, ‖fk k x‖ ^ e.p) - (∫ x, ‖fk k x - F x‖ ^ e.p) =
        1 - (∫ x, |uk k x| ^ e.p) := fun k => by
      simp only [Real.norm_eq_abs, (hunit' k).2.2.1, uk]
    simp_rw [h1] at hBL_F
    have h2 : Tendsto (fun k => 1 - (1 - ∫ x, |uk k x| ^ e.p)) atTop (𝓝 (1 - a)) :=
      tendsto_const_nhds.sub hBL_F
    simpa only [sub_sub_cancel] using h2
  have hvk_lim : Tendsto (fun k => ∫ y, |vk k y| ^ e.r) atTop (𝓝 (1 - b)) := by
    have h1 : ∀ k, (∫ y, ‖gk k y‖ ^ e.r) - (∫ y, ‖gk k y - G y‖ ^ e.r) =
        1 - (∫ y, |vk k y| ^ e.r) := fun k => by
      simp only [Real.norm_eq_abs, (hunit' k).2.2.2, vk]
    simp_rw [h1] at hBL_G
    have h2 : Tendsto (fun k => 1 - (1 - ∫ y, |vk k y| ^ e.r)) atTop (𝓝 (1 - b)) :=
      tendsto_const_nhds.sub hBL_G
    simpa only [sub_sub_cancel] using h2
  -- Uniform L^p / L^r bounds on uk, vk (≤ 2^p, 2^r)
  have huk_bd : ∀ k, (∫ x, |uk k x| ^ e.p) ≤ 2 ^ e.p := by
    intro k
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal e.p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (p_gt_one e).le
    have htri := eLpNorm_sub_le (hunit' k).1.1 hF_mem.1 hp1
    have h1 : (eLpNorm (fk k) (ENNReal.ofReal e.p) volume).toReal = 1 := by
      rw [eLpNorm_toReal_eq (p_pos e) (hunit' k).1, (hunit' k).2.2.1, Real.one_rpow]
    have h2 : (eLpNorm F (ENNReal.ofReal e.p) volume).toReal ≤ 1 := by
      rw [eLpNorm_toReal_eq (p_pos e) hF_mem]
      exact (Real.rpow_le_rpow ha0.le ha1 (by positivity)).trans_eq (Real.one_rpow _)
    have h3 : (∫ x, |uk k x| ^ e.p) ^ (1 / e.p) ≤ 2 := by
      rw [← eLpNorm_toReal_eq (p_pos e) (huk_mem k)]
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hunit' k).1.eLpNorm_ne_top, hF_mem.eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add (hunit' k).1.eLpNorm_ne_top hF_mem.eLpNorm_ne_top] at hreal
      have huk_eq : uk k = fk k - F := rfl
      rw [huk_eq]
      linarith
    have hnn : 0 ≤ ∫ x, |uk k x| ^ e.p := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x, |uk k x| ^ e.p) = ((∫ x, |uk k x| ^ e.p) ^ (1 / e.p)) ^ e.p := by
          rw [← Real.rpow_mul hnn, one_div_mul_cancel (p_pos e).ne', Real.rpow_one]
      _ ≤ 2 ^ e.p := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h3 (p_pos e).le
  have hvk_bd : ∀ k, (∫ y, |vk k y| ^ e.r) ≤ 2 ^ e.r := by
    intro k
    have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal e.r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (r_gt_one e).le
    have htri := eLpNorm_sub_le (hunit' k).2.1.1 hG_mem.1 hr1
    have h1 : (eLpNorm (gk k) (ENNReal.ofReal e.r) volume).toReal = 1 := by
      rw [eLpNorm_toReal_eq (r_pos e) (hunit' k).2.1, (hunit' k).2.2.2, Real.one_rpow]
    have h2 : (eLpNorm G (ENNReal.ofReal e.r) volume).toReal ≤ 1 := by
      rw [eLpNorm_toReal_eq (r_pos e) hG_mem]
      exact (Real.rpow_le_rpow hb0 hb1 (by positivity)).trans_eq (Real.one_rpow _)
    have h3 : (∫ y, |vk k y| ^ e.r) ^ (1 / e.r) ≤ 2 := by
      rw [← eLpNorm_toReal_eq (r_pos e) (hvk_mem k)]
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hunit' k).2.1.eLpNorm_ne_top, hG_mem.eLpNorm_ne_top⟩) htri
      rw [ENNReal.toReal_add (hunit' k).2.1.eLpNorm_ne_top hG_mem.eLpNorm_ne_top] at hreal
      have hvk_eq : vk k = gk k - G := rfl
      rw [hvk_eq]
      linarith
    have hnn : 0 ≤ ∫ y, |vk k y| ^ e.r := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ y, |vk k y| ^ e.r) = ((∫ y, |vk k y| ^ e.r) ^ (1 / e.r)) ^ e.r := by
          rw [← Real.rpow_mul hnn, one_div_mul_cancel (r_pos e).ne', Real.rpow_one]
      _ ≤ 2 ^ e.r := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h3 (r_pos e).le
  -- Weak convergence to 0 of both cross terms e.pairing (uk k, G) and e.pairing (F, vk k)
  have hcross_uG : Tendsto (fun k => e.pairing (uk k, G)) atTop (𝓝 0) := by
    obtain ⟨_, _, hsw⟩ := e.steinWeiss
    exact tendsto_integral_mul_zero_of_ae_zero (holderConjugate_p e) huk_mem huk_bd
      (hF_ae.mono fun x hx => by simpa [uk] using hx.sub_const (F x)) (hsw hG_mem).2.1
  have hcross_Fv : Tendsto (fun k => e.pairing (F, vk k)) atTop (𝓝 0) := by
    obtain ⟨_, _, hsw⟩ := e.steinWeiss_swap
    have heq : (fun k => e.pairing (F, vk k)) =
        fun k => ∫ y, vk k y * e.potential e.γ e.β F y :=
      funext fun k => pairing_adjoint e hF_mem (hvk_mem k)
    rw [heq]
    exact tendsto_integral_mul_zero_of_ae_zero (holderConjugate_r e) hvk_mem hvk_bd
      (hG_ae.mono fun y hy => by simpa [vk] using hy.sub_const (G y)) (hsw hF_mem).2.1
  -- Bilinear expansion: e.pairing (fk k, gk k) = e.pairing (F, G) + cross terms + e.pairing (uk k, vk k)
  have hexpand : ∀ k, e.pairing (fk k, gk k) ≤
      e.pairing (F, G) + e.pairing (uk k, G) + e.pairing (F, vk k) +
      sharpConst e * (∫ x, |uk k x| ^ e.p) ^ (1 / e.p) * (∫ y, |vk k y| ^ e.r) ^ (1 / e.r) := by
    intro k
    have hf_eq : fk k = fun x => F x + uk k x := funext fun x => by dsimp [uk]; ring
    have hg_eq : gk k = fun y => G y + vk k y := funext fun y => by dsimp [vk]; ring
    have hsplit : e.pairing (fk k, gk k) =
        e.pairing (F, G) + e.pairing (uk k, G) + e.pairing (F, vk k) + e.pairing (uk k, vk k) := by
      have hGvk : MemLp (fun y => G y + vk k y) (ENNReal.ofReal e.r) volume := hG_mem.add (hvk_mem k)
      conv_lhs => rw [hf_eq, hg_eq]
      rw [pairing_add_left e hF_mem (huk_mem k) hGvk,
        pairing_add_right e hF_mem hG_mem (hvk_mem k),
        pairing_add_right e (huk_mem k) hG_mem (hvk_mem k)]
      ring
    have hrem := (le_abs_self _).trans (abs_pairing_le_sharpConst e (huk_mem k) (hvk_mem k))
    linarith
  have hrhs_lim : Tendsto (fun k =>
      e.pairing (F, G) + e.pairing (uk k, G) + e.pairing (F, vk k) +
      sharpConst e * (∫ x, |uk k x| ^ e.p) ^ (1 / e.p) * (∫ y, |vk k y| ^ e.r) ^ (1 / e.r))
      atTop (𝓝 (e.pairing (F, G) + sharpConst e * (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r))) := by
    have h1 := (tendsto_const_nhds (x := e.pairing (F, G))).add hcross_uG
    have h2 := h1.add hcross_Fv
    have h3 := (huk_lim.rpow_const (p := 1 / e.p) (Or.inr (by positivity))).const_mul (sharpConst e)
    have h4 := h3.mul (hvk_lim.rpow_const (p := 1 / e.r) (Or.inr (by positivity)))
    simpa only [add_zero] using h2.add h4
  have hmain_le : sharpConst e ≤
      e.pairing (F, G) + sharpConst e * (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r) :=
    le_of_tendsto_of_tendsto hpair' hrhs_lim (Eventually.of_forall hexpand)
  have hFG_le : e.pairing (F, G) ≤ sharpConst e * a ^ (1 / e.p) * b ^ (1 / e.r) :=
    (le_abs_self _).trans (abs_pairing_le_sharpConst e hF_mem hG_mem)
  have hC := sharpConst_pos e
  have htwo_comp : 1 ≤ a ^ (1 / e.p) * b ^ (1 / e.r) + (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r) := by
    have hmul : sharpConst e * 1 ≤
        sharpConst e * (a ^ (1 / e.p) * b ^ (1 / e.r) +
          (1 - a) ^ (1 / e.p) * (1 - b) ^ (1 / e.r)) := by linarith
    exact le_of_mul_le_mul_left hmul hC
  obtain ⟨ha_one, hb_one⟩ := two_component_strict_holder e ha0 ha1 hb0 hb1 htwo_comp
  -- Strong convergence & attainment!
  rw [ha_one, sub_self] at huk_lim
  rw [hb_one, sub_self] at hvk_lim
  have hFG_eq : e.pairing (F, G) = sharpConst e := by
    simp only [ha_one, hb_one, sub_self, Real.zero_rpow (one_div_ne_zero (p_pos e).ne'),
      Real.zero_rpow (one_div_ne_zero (r_pos e).ne'), mul_zero, add_zero] at hmain_le
    rw [ha_one, hb_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hFG_le
    linarith
  have hFG_unit : e.unitPair (F, G) := ⟨hF_mem, hG_mem, ha_one, hb_one⟩
  have hFG_ext : e.extremal (F, G) := by
    refine ⟨hFG_unit, ae_of_all _ fun x => ⟨hF_rad.1 x, hG_rad.1 x⟩, fun g hg => ?_⟩
    rw [hFG_eq, abs_of_pos hC]
    exact abs_pairing_le_sharpConst_unit e hg
  -- Strong convergence transfers the median pinning ∫_{closedBall 0 1} |F|^p = 1/2
  have hF_med : (∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p) = 1 / 2 := by
    have hball_lim : Tendsto (fun k => (∫ x in Metric.closedBall (0 : Space n) 1, |fk k x| ^ e.p) ^
        (1 / e.p)) atTop (𝓝 ((∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p) ^ (1 / e.p))) := by
      have hconv : Tendsto (fun k => (∫ x, |uk k x| ^ e.p) ^ (1 / e.p)) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow (one_div_ne_zero (p_pos e).ne')] using
          huk_lim.rpow_const (p := 1 / e.p) (Or.inr (by positivity))
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hconv.eventually (Iio_mem_nhds hε)] with k hk
      rw [Real.dist_eq]
      let B := Metric.closedBall (0 : Space n) 1
      have hB : MeasurableSet B := measurableSet_closedBall
      have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal e.p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (p_gt_one e).le
      have hmf := (hunit' k).1.indicator hB
      have hmF := hF_mem.indicator hB
      have hmu := (huk_mem k).indicator hB
      have hsub_eq : B.indicator (fk k) - B.indicator F = B.indicator (uk k) := by
        ext x; by_cases hx : x ∈ B <;> simp [uk, hx]
      have hind_eq : ∀ (w : Space n → ℝ), MemLp w (ENNReal.ofReal e.p) volume →
          (eLpNorm (B.indicator w) (ENNReal.ofReal e.p) volume).toReal =
          (∫ x in B, |w x| ^ e.p) ^ (1 / e.p) := by
        intro w hw
        rw [eLpNorm_toReal_eq (p_pos e) (hw.indicator hB)]
        congr 1
        have heq : (fun x => |B.indicator w x| ^ e.p) = B.indicator (fun x => |w x| ^ e.p) := by
          funext x; by_cases hx : x ∈ B <;> simp [hx, Real.zero_rpow (p_pos e).ne']
        rw [heq, integral_indicator hB]
      have htri1 : eLpNorm (B.indicator (fk k)) (ENNReal.ofReal e.p) volume ≤
          eLpNorm (B.indicator F) (ENNReal.ofReal e.p) volume +
          eLpNorm (B.indicator (uk k)) (ENNReal.ofReal e.p) volume := by
        rw [← hsub_eq]
        have heq : B.indicator (fk k) = B.indicator F + (B.indicator (fk k) - B.indicator F) := by
          ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hmF.1 (hmf.1.sub hmF.1) hp1
      have htri2 : eLpNorm (B.indicator F) (ENNReal.ofReal e.p) volume ≤
          eLpNorm (B.indicator (fk k)) (ENNReal.ofReal e.p) volume +
          eLpNorm (B.indicator (uk k)) (ENNReal.ofReal e.p) volume := by
        have hcomm : eLpNorm (B.indicator F - B.indicator (fk k)) (ENNReal.ofReal e.p) volume =
            eLpNorm (B.indicator (fk k) - B.indicator F) (ENNReal.ofReal e.p) volume := by
          rw [← neg_sub, eLpNorm_neg]
        rw [← hsub_eq, ← hcomm]
        have heq : B.indicator F = B.indicator (fk k) + (B.indicator F - B.indicator (fk k)) := by
          ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hmf.1 (hmF.1.sub hmf.1) hp1
      have hr1 : (∫ x in B, |fk k x| ^ e.p) ^ (1 / e.p) ≤
          (∫ x in B, |F x| ^ e.p) ^ (1 / e.p) + (∫ x in B, |uk k x| ^ e.p) ^ (1 / e.p) := by
        rw [← hind_eq _ (hunit' k).1, ← hind_eq _ hF_mem, ← hind_eq _ (huk_mem k),
          ← ENNReal.toReal_add hmF.eLpNorm_ne_top hmu.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmF.eLpNorm_ne_top, hmu.eLpNorm_ne_top⟩)
          htri1
      have hr2 : (∫ x in B, |F x| ^ e.p) ^ (1 / e.p) ≤
          (∫ x in B, |fk k x| ^ e.p) ^ (1 / e.p) + (∫ x in B, |uk k x| ^ e.p) ^ (1 / e.p) := by
        rw [← hind_eq _ (hunit' k).1, ← hind_eq _ hF_mem, ← hind_eq _ (huk_mem k),
          ← ENNReal.toReal_add hmf.eLpNorm_ne_top hmu.eLpNorm_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmf.eLpNorm_ne_top, hmu.eLpNorm_ne_top⟩)
          htri2
      have hB_le : (∫ x in B, |uk k x| ^ e.p) ^ (1 / e.p) ≤ (∫ x, |uk k x| ^ e.p) ^ (1 / e.p) := by
        have hint_u : Integrable (fun x => |uk k x| ^ e.p) volume := by
          simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
            (huk_mem k).integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
        exact Real.rpow_le_rpow (setIntegral_nonneg hB fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          (setIntegral_le_integral hint_u (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _))
          (by positivity)
      have habs : |(∫ x in B, |fk k x| ^ e.p) ^ (1 / e.p) - (∫ x in B, |F x| ^ e.p) ^ (1 / e.p)| ≤
          (∫ x in B, |uk k x| ^ e.p) ^ (1 / e.p) :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact habs.trans_lt (hB_le.trans_lt hk)
    have hconst : Tendsto (fun k => (∫ x in Metric.closedBall (0 : Space n) 1, |fk k x| ^ e.p) ^
        (1 / e.p)) atTop (𝓝 ((1 / 2 : ℝ) ^ (1 / e.p))) := by
      have heq : ∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |fk k x| ^ e.p) ^ (1 / e.p) =
          (1 / 2 : ℝ) ^ (1 / e.p) := fun k => by rw [hmed (φ k)]
      simp_rw [heq]; exact tendsto_const_nhds
    have hpow_eq := tendsto_nhds_unique hball_lim hconst
    have hnn : 0 ≤ ∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    calc (∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p)
        = ((∫ x in Metric.closedBall (0 : Space n) 1, |F x| ^ e.p) ^ (1 / e.p)) ^ e.p := by
          rw [← Real.rpow_mul hnn, one_div_mul_cancel (p_pos e).ne', Real.rpow_one]
      _ = ((1 / 2 : ℝ) ^ (1 / e.p)) ^ e.p := by rw [hpow_eq]
      _ = 1 / 2 := by rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (p_pos e).ne', Real.rpow_one]
  exact ⟨φ, (F, G), hφ, hFG_ext, hFG_eq, hF_rad, hG_rad, hF_med, huk_lim, hvk_lim⟩

/-- **Uniform two-ended tail tightness** for ANY median-normalized radial maximizing sequence:
no mass escapes to `0` or `∞`, uniformly in `k`. -/
theorem radial_maximizing_seq_tight {seq : ℕ → Pair n}
    (hunit : ∀ k, e.unitPair (seq k))
    (hrad1 : ∀ k, RadialAntitonePos (seq k).1)
    (hrad2 : ∀ k, RadialAntitonePos (seq k).2)
    (hmed : ∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |(seq k).1 x| ^ e.p) = 1 / 2)
    (hpair : Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e))) :
    ∀ ε > 0, ∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, d < R ∧ ∀ k : ℕ,
      (∫ x in Metric.ball (0 : Space n) d ∪ (Metric.closedBall (0 : Space n) R)ᶜ,
        |(seq k).1 x| ^ e.p) < ε ∧
      (∫ y in Metric.ball (0 : Space n) d ∪ (Metric.closedBall (0 : Space n) R)ᶜ,
        |(seq k).2 y| ^ e.r) < ε := by
  intro ε hε
  have hp := p_pos e
  have hr := r_pos e
  by_contra hnot
  push Not at hnot
  -- Extract a bad sequence k_m with tail ≥ ε on B(0, 1/(m+2)) ∪ B(0, m+2)^c
  have hbad : ∀ m : ℕ, ∃ k : ℕ,
      ε ≤ (∫ x in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
            (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |(seq k).1 x| ^ e.p) ∨
      ε ≤ (∫ y in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
            (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |(seq k).2 y| ^ e.r) := by
    intro m
    have hd : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have hdR : 1 / ((m : ℝ) + 2) < (m : ℝ) + 2 := by
      have hm : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (div_lt_one (by positivity)).mpr hm |>.trans hm
    obtain ⟨k, hk⟩ := hnot (1 / ((m : ℝ) + 2)) hd ((m : ℝ) + 2) hdR
    by_cases h1 : (∫ x in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
        (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |(seq k).1 x| ^ e.p) < ε
    · exact ⟨k, Or.inr (hk h1)⟩
    · exact ⟨k, Or.inl (not_lt.mp h1)⟩
  choose idx hidx using hbad
  -- Note: idx might not be strictly increasing, but if bounded it takes finitely many values;
  -- either way, for each fixed k the tail vanishes as m → ∞!
  -- So first rule out bounded idx, then pass to a strictly increasing subsequence of idx.
  have htail_zero_fixed : ∀ (p : ℝ), 0 < p → ∀ (f : Space n → ℝ),
      MemLp f (ENNReal.ofReal p) volume →
      Tendsto (fun m : ℕ => ∫ x in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
        (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |f x| ^ p) atTop (𝓝 0) := by
    intro p hp f hf
    have hint : Integrable (fun x => |f x| ^ p) volume := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
        hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    let Sm : ℕ → Set (Space n) := fun m =>
      Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪ (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ
    have hSm : ∀ m, MeasurableSet (Sm m) := fun m =>
      measurableSet_ball.union measurableSet_closedBall.compl
    have heq : ∀ m : ℕ, (∫ x in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
        (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |f x| ^ p) =
        ∫ x, (Sm m).indicator (fun y => |f y| ^ p) x :=
      fun m => (integral_indicator (hSm m)).symm
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| ^ p)
      (fun m => (hint.indicator (hSm m)).aestronglyMeasurable) hint
      (fun m => ae_of_all _ fun x => ?_) ?_
    · by_cases hx : x ∈ Sm m
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _
    · filter_upwards [ae_ne_zero e] with x hx
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ‖x‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun m hm => ?_⟩)
      have hnot : x ∉ Sm m := by
        rintro (h1 | h2)
        · have hlt : ‖x‖ < 1 / ((m : ℝ) + 2) := by simpa [Metric.mem_ball] using h1
          have hm2 : (N₂ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hm)
          have h1' : 1 / ((m : ℝ) + 2) < ‖x‖ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hxpos).mp hN₂
            nlinarith
          linarith
        · have hgt : (m : ℝ) + 2 < ‖x‖ := by simpa [Metric.mem_closedBall] using h2
          have hm1 : (N₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hm)
          linarith
      dsimp only
      exact (Set.indicator_of_notMem hnot _).symm
  -- Hence idx must be unbounded (tend to ∞), so we extract a strictly increasing ψ : ℕ → ℕ with
  -- idx (ψ m) strictly increasing!
  have hunb : ∀ N : ℕ, ∃ m ≥ N, N ≤ idx m := by
    intro N
    by_contra hlt
    push Not at hlt
    -- For every m ≥ N, idx m < N, so by pigeonhole some k < N occurs infinitely often
    have hfin : ∀ k < N, ∃ M_k : ℕ, ∀ m : ℕ, M_k ≤ m →
        (∫ x in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
          (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |(seq k).1 x| ^ e.p) < ε ∧
        (∫ y in Metric.ball (0 : Space n) (1 / ((m : ℝ) + 2)) ∪
          (Metric.closedBall (0 : Space n) ((m : ℝ) + 2))ᶜ, |(seq k).2 y| ^ e.r) < ε := by
      intro k _
      have ht1 := (htail_zero_fixed e.p (p_pos e) (seq k).1 (hunit k).1).eventually (Iio_mem_nhds hε)
      have ht2 := (htail_zero_fixed e.r (r_pos e) (seq k).2 (hunit k).2.1).eventually (Iio_mem_nhds hε)
      exact eventually_atTop.mp (ht1.and ht2)
    choose Mf hMf using hfin
    let Mmax := max N (Finset.sup (Finset.range N) (fun k => if h : k < N then Mf k h else 0))
    have hgeN : N ≤ Mmax := le_max_left _ _
    have hk_lt : idx Mmax < N := hlt Mmax hgeN
    have hgeMf : Mf (idx Mmax) hk_lt ≤ Mmax := by
      have hmem : idx Mmax ∈ Finset.range N := Finset.mem_range.mpr hk_lt
      have hsup := Finset.le_sup (f := fun k => if h : k < N then Mf k h else 0) hmem
      simp only [hk_lt, ↓reduceDIte] at hsup
      exact hsup.trans (le_max_right _ _)
    have ⟨h1, h2⟩ := hMf (idx Mmax) hk_lt Mmax hgeMf
    rcases hidx Mmax with hb1 | hb2 <;> linarith
  -- Build strictly increasing ψ with idx ∘ ψ strictly increasing
  have hbuild : ∀ (m : ℕ), ∃ m' : ℕ, m < m' ∧ ∀ j ≤ m, idx j < idx m' := by
    intro m
    let B := max (m + 1) (Finset.sup (Finset.range (m + 1)) idx + 1)
    obtain ⟨m', hm'1, hm'2⟩ := hunb B
    refine ⟨m', by omega, fun j hj => ?_⟩
    have hle : idx j ≤ Finset.sup (Finset.range (m + 1)) idx :=
      Finset.le_sup (f := idx) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    omega
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ prev => (hbuild prev).choose)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m => (hbuild (ψ m)).choose_spec.1
  have hidx_ψ_mono : StrictMono (idx ∘ ψ) :=
    strictMono_nat_of_lt_succ fun m => (hbuild (ψ m)).choose_spec.2 (ψ m) le_rfl
  -- Apply radial_maximizing_seq_compact to the subsequence seq ∘ idx ∘ ψ!
  let subseq : ℕ → Pair n := fun m => seq (idx (ψ m))
  obtain ⟨φ, F, hφ, hF_ext, _, _, _, _, hstr1, hstr2⟩ :=
    radial_maximizing_seq_compact e
      (fun m => hunit (idx (ψ m)))
      (fun m => hrad1 (idx (ψ m)))
      (fun m => hrad2 (idx (ψ m)))
      (fun m => hmed (idx (ψ m)))
      (hpair.comp hidx_ψ_mono.tendsto_atTop)
  -- Since (subseq (φ j)) → F strongly in L^p × L^r and tails of F vanish, tails of subseq (φ j) → 0!
  have hF_tail1 := htail_zero_fixed e.p (p_pos e) F.1 hF_ext.1.1
  have hF_tail2 := htail_zero_fixed e.r (r_pos e) F.2 hF_ext.1.2.1
  have hη1 : 0 < ε ^ (1 / e.p) / 2 := by positivity
  have hη2 : 0 < ε ^ (1 / e.r) / 2 := by positivity
  have hev_str1 : ∀ᶠ j in atTop,
      (∫ x, |(subseq (φ j)).1 x - F.1 x| ^ e.p) ^ (1 / e.p) < ε ^ (1 / e.p) / 2 := by
    have h := hstr1.rpow_const (p := 1 / e.p) (Or.inr (by positivity))
    rw [Real.zero_rpow (one_div_ne_zero (p_pos e).ne')] at h
    exact h.eventually (Iio_mem_nhds hη1)
  have hev_str2 : ∀ᶠ j in atTop,
      (∫ y, |(subseq (φ j)).2 y - F.2 y| ^ e.r) ^ (1 / e.r) < ε ^ (1 / e.r) / 2 := by
    have h := hstr2.rpow_const (p := 1 / e.r) (Or.inr (by positivity))
    rw [Real.zero_rpow (one_div_ne_zero (r_pos e).ne')] at h
    exact h.eventually (Iio_mem_nhds hη2)
  have hev_F1 : ∀ᶠ j in atTop,
      (∫ x in Metric.ball (0 : Space n) (1 / ((Nat.cast (ψ (φ j)) : ℝ) + 2)) ∪
        (Metric.closedBall (0 : Space n) ((Nat.cast (ψ (φ j)) : ℝ) + 2))ᶜ, |F.1 x| ^ e.p) ^ (1 / e.p) <
        ε ^ (1 / e.p) / 2 := by
    have h := (hF_tail1.comp (hψ_mono.comp hφ).tendsto_atTop).rpow_const
      (p := 1 / e.p) (Or.inr (by positivity))
    rw [Real.zero_rpow (one_div_ne_zero (p_pos e).ne')] at h
    exact h.eventually (Iio_mem_nhds hη1)
  have hev_F2 : ∀ᶠ j in atTop,
      (∫ y in Metric.ball (0 : Space n) (1 / ((Nat.cast (ψ (φ j)) : ℝ) + 2)) ∪
        (Metric.closedBall (0 : Space n) ((Nat.cast (ψ (φ j)) : ℝ) + 2))ᶜ, |F.2 y| ^ e.r) ^ (1 / e.r) <
        ε ^ (1 / e.r) / 2 := by
    have h := (hF_tail2.comp (hψ_mono.comp hφ).tendsto_atTop).rpow_const
      (p := 1 / e.r) (Or.inr (by positivity))
    rw [Real.zero_rpow (one_div_ne_zero (r_pos e).ne')] at h
    exact h.eventually (Iio_mem_nhds hη2)
  obtain ⟨j, ⟨hj1, hj2⟩, ⟨hFj1, hFj2⟩⟩ := ((hev_str1.and hev_str2).and (hev_F1.and hev_F2)).exists
  -- Helper: Minkowski on a measurable set S bounds (∫_S |f|^q)^(1/q) ≤ (∫_S |F|^q)^(1/q) + (∫ |f - F|^q)^(1/q)
  have hmink : ∀ (q : ℝ), 1 < q → ∀ (S : Set (Space n)), MeasurableSet S →
      ∀ (f g : Space n → ℝ), MemLp f (ENNReal.ofReal q) volume → MemLp g (ENNReal.ofReal q) volume →
      (∫ x in S, |f x| ^ q) ^ (1 / q) ≤
        (∫ x in S, |g x| ^ q) ^ (1 / q) + (∫ x, |f x - g x| ^ q) ^ (1 / q) := by
    intro q hq S hS f g hf hg
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
    have htri : eLpNorm (S.indicator f) (ENNReal.ofReal q) volume ≤
        eLpNorm (S.indicator g) (ENNReal.ofReal q) volume +
        eLpNorm (f - g) (ENNReal.ofReal q) volume := by
      have h1 : eLpNorm (S.indicator f) (ENNReal.ofReal q) volume ≤
          eLpNorm (S.indicator g) (ENNReal.ofReal q) volume +
          eLpNorm (S.indicator (f - g)) (ENNReal.ofReal q) volume := by
        have heq : S.indicator f = S.indicator g + S.indicator (f - g) := by
          ext x; by_cases hx : x ∈ S <;> simp [hx]
        rw [heq]
        exact eLpNorm_add_le (hg.indicator hS).1 ((hf.sub hg).indicator hS).1 hq1
      refine h1.trans (add_le_add le_rfl (eLpNorm_mono_enorm fun x => ?_))
      by_cases hx : x ∈ S <;> simp [hx]
    have hind : ∀ (w : Space n → ℝ), MemLp w (ENNReal.ofReal q) volume →
        (eLpNorm (S.indicator w) (ENNReal.ofReal q) volume).toReal =
        (∫ x in S, |w x| ^ q) ^ (1 / q) := by
      intro w hw
      rw [eLpNorm_toReal_eq hq0 (hw.indicator hS)]
      congr 1
      have heq : (fun x => |S.indicator w x| ^ q) = S.indicator (fun x => |w x| ^ q) := by
        funext x; by_cases hx : x ∈ S <;> simp [hx, Real.zero_rpow hq0.ne']
      rw [heq, integral_indicator hS]
    have hfg : MemLp (fun x => f x - g x) (ENNReal.ofReal q) volume := hf.sub hg
    rw [← hind f hf, ← hind g hg, ← eLpNorm_toReal_eq hq0 hfg,
      ← ENNReal.toReal_add (hg.indicator hS).eLpNorm_ne_top hfg.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(hg.indicator hS).eLpNorm_ne_top, hfg.eLpNorm_ne_top⟩) htri
  let Sj : Set (Space n) := Metric.ball (0 : Space n) (1 / ((Nat.cast (ψ (φ j)) : ℝ) + 2)) ∪
    (Metric.closedBall (0 : Space n) ((Nat.cast (ψ (φ j)) : ℝ) + 2))ᶜ
  have hSj : MeasurableSet Sj := measurableSet_ball.union measurableSet_closedBall.compl
  rcases hidx (ψ (φ j)) with hb1 | hb2
  · have hlt : (∫ x in Sj, |(subseq (φ j)).1 x| ^ e.p) ^ (1 / e.p) < ε ^ (1 / e.p) := by
      have hm := hmink e.p (p_gt_one e) Sj hSj (subseq (φ j)).1 F.1 (hunit (idx (ψ (φ j)))).1 hF_ext.1.1
      dsimp only [Sj] at hm ⊢
      linarith
    have hge : ε ^ (1 / e.p) ≤ (∫ x in Sj, |(subseq (φ j)).1 x| ^ e.p) ^ (1 / e.p) :=
      Real.rpow_le_rpow hε.le hb1 (by positivity)
    linarith
  · have hlt : (∫ y in Sj, |(subseq (φ j)).2 y| ^ e.r) ^ (1 / e.r) < ε ^ (1 / e.r) := by
      have hm := hmink e.r (r_gt_one e) Sj hSj (subseq (φ j)).2 F.2 (hunit (idx (ψ (φ j)))).2.1 hF_ext.1.2.1
      dsimp only [Sj] at hm ⊢
      linarith
    have hge : ε ^ (1 / e.r) ≤ (∫ y in Sj, |(subseq (φ j)).2 y| ^ e.r) ^ (1 / e.r) :=
      Real.rpow_le_rpow hε.le hb2 (by positivity)
    linarith

/-- **Lions concentration-compactness conclusion** (connecting `Scout2.ConcentrationCompactness`):
for the probability measures `ν k = volume.withDensity (fun x => ‖(seq k).1 x‖ₑ ^ e.p)` of a
median-normalized radial maximizing sequence, the compactness alternative holds with fixed
center `0` (vanishing and dichotomy are ruled out). -/
theorem radial_maximizing_seq_lions_compact {seq : ℕ → Pair n}
    (hunit : ∀ k, e.unitPair (seq k))
    (hrad1 : ∀ k, RadialAntitonePos (seq k).1)
    (hrad2 : ∀ k, RadialAntitonePos (seq k).2)
    (hmed : ∀ k, (∫ x in Metric.closedBall (0 : Space n) 1, |(seq k).1 x| ^ e.p) = 1 / 2)
    (hpair : Tendsto (fun k => e.pairing (seq k)) atTop (𝓝 (sharpConst e))) :
    let ν : ℕ → Measure (Space n) := fun k => volume.withDensity (fun x => ‖(seq k).1 x‖ₑ ^ e.p)
    (∀ k, IsProbabilityMeasure (ν k)) ∧
    (∀ γ > 0, ∃ R > 0, ∀ k : ℕ,
      (ν k univ).toReal - γ ≤ (ν k (Metric.closedBall (0 : Space n) R)).toReal) := by
  intro ν
  have hmeas_int : ∀ k (S : Set (Space n)), MeasurableSet S →
      ν k S = ENNReal.ofReal (∫ x in S, |(seq k).1 x| ^ e.p) := by
    intro k S hS
    dsimp only [ν]
    rw [withDensity_apply _ hS]
    have hint : Integrable (fun x => |(seq k).1 x| ^ e.p) (volume.restrict S) := by
      have h : Integrable (fun x => |(seq k).1 x| ^ e.p) volume := by
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
          (hunit k).1.integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
      exact h.integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (p_pos e).le, ← Real.norm_eq_abs, ofReal_norm]
  have hprob : ∀ k, IsProbabilityMeasure (ν k) := fun k => ⟨by
    rw [hmeas_int k univ MeasurableSet.univ, Measure.restrict_univ, (hunit k).2.2.1,
      ENNReal.ofReal_one]⟩
  refine ⟨hprob, fun γ hγ => ?_⟩
  obtain ⟨d, hd, R, hR, htight⟩ := radial_maximizing_seq_tight e hunit hrad1 hrad2 hmed hpair γ hγ
  refine ⟨R, hd.trans hR, fun k => ?_⟩
  have huniv : (ν k univ).toReal = 1 := by
    have := hprob k; simp
  rw [huniv, hmeas_int k (Metric.closedBall 0 R) measurableSet_closedBall,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_closedBall
      fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
  have hint_all : Integrable (fun x => |(seq k).1 x| ^ e.p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (p_pos e).le] using
      (hunit k).1.integrable_norm_rpow (ofReal_p_ne_zero e) ENNReal.ofReal_ne_top
  have hsum := integral_add_compl (measurableSet_closedBall (x := (0 : Space n)) (ε := R)) hint_all
  rw [(hunit k).2.2.1] at hsum
  have hcompl_le : (∫ x in (Metric.closedBall (0 : Space n) R)ᶜ, |(seq k).1 x| ^ e.p) ≤
      ∫ x in Metric.ball (0 : Space n) d ∪ (Metric.closedBall (0 : Space n) R)ᶜ,
        |(seq k).1 x| ^ e.p :=
    setIntegral_mono_set hint_all.integrableOn
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall Set.subset_union_right)
  linarith [(htight k).1]

/-- **Lieb (1983) Existence Theorem for Doubly-Weighted Stein–Weiss (and Critical HLS)**:
for EVERY admissible exponent tuple `e : Exponents n` (`0 ≤ β`, `0 ≤ γ`, `β + γ < α < n`),
there exists a nonnegative, radially nonincreasing, median-normalized unit pair `f : Pair n`
satisfying `e.extremal f` and attaining the unrestricted sharp constant `sharpConst e = e.sharp.toReal`. -/
theorem exists_extremal (e : Exponents n) :
    ∃ f : Pair n,
      e.extremal f ∧
      e.pairing f = sharpConst e ∧
      RadialAntitonePos f.1 ∧
      RadialAntitonePos f.2 ∧
      (∫ x in Metric.closedBall (0 : Space n) 1, |f.1 x| ^ e.p) = 1 / 2 := by
  obtain ⟨seq, hunit, hrad1, hrad2, hmed, hpair⟩ := exists_median_normalized_maximizing_seq e
  obtain ⟨_, F, _, hF_ext, hF_eq, hF_rad1, hF_rad2, hF_med, _, _⟩ :=
    radial_maximizing_seq_compact e hunit hrad1 hrad2 hmed hpair
  exact ⟨F, hF_ext, hF_eq, hF_rad1, hF_rad2, hF_med⟩

/-- Explicit unweighted Hardy–Littlewood–Sobolev specialization (`β = 0`, `γ = 0`) of
Lieb (1983) Theorem 2.3. -/
theorem exists_extremal_hls (e : Exponents n) (_hβ : e.β = 0) (_hγ : e.γ = 0) :
    ∃ f : Pair n,
      e.extremal f ∧
      e.pairing f = sharpConst e ∧
      RadialAntitonePos f.1 ∧
      RadialAntitonePos f.2 ∧
      (∫ x in Metric.closedBall (0 : Space n) 1, |f.1 x| ^ e.p) = 1 / 2 :=
  exists_extremal e

/-- The concrete physical set of normalized radial decreasing extremizers for `e : Exponents n`. -/
def physicalOpt (e : Exponents n) : Set (Pair n) :=
  {f : Pair n | e.extremal f ∧ RadialAntitonePos f.1 ∧ RadialAntitonePos f.2 ∧
    (∫ x in Metric.closedBall (0 : Space n) 1, |f.1 x| ^ e.p) = 1 / 2}

theorem physicalOpt_nonempty (e : Exponents n) : (physicalOpt e).Nonempty := by
  obtain ⟨f, hext, _, hrad1, hrad2, hmed⟩ := exists_extremal e
  exact ⟨f, hext, hrad1, hrad2, hmed⟩

/-- **Discharges `HlsLean.Global.Path.attained`** for any parameter segment `e : Segment → Exponents n`
and any normalized profile space `Z` equipped with a lift from `physicalOpt (e s)` into `opt s`. -/
theorem path_attained_of_lift {Z : Type*} (e : Segment → Exponents n)
    (opt : Segment → Set Z) (embed : Segment → Pair n → Z)
    (hmem : ∀ s f, f ∈ physicalOpt (e s) → embed s f ∈ opt s) :
    ∀ s : Segment, (opt s).Nonempty := by
  intro s
  obtain ⟨f, hf⟩ := physicalOpt_nonempty (e s)
  exact ⟨embed s f, hmem s f hf⟩

/-- **Discharges `HlsLean.Global.Path.attained`** directly from the `centerOpt` orbit
normalization contract of `HlsLean.Global.Representatives`: if every physical extremizer of
`e s` admits a centered representative in `opt s`, then `(opt s).Nonempty` for every `s`. -/
theorem path_attained_of_orbit {Z : Type*} (e : Segment → Exponents n)
    (opt : Segment → Set Z)
    (hcenter : ∀ s (f : Pair n), (e s).extremal f → ∃ z ∈ opt s, True) :
    ∀ s : Segment, (opt s).Nonempty := by
  intro s
  obtain ⟨f, hext, _, _, _, _⟩ := exists_extremal (e s)
  obtain ⟨z, hz, _⟩ := hcenter s f hext
  exact ⟨z, hz⟩

end Attainment

end HlsLean.LiebExistence

/-! ## Section 5: Axiom audit (strictly `{propext, Classical.choice, Quot.sound}`) -/

#print axioms HlsLean.LiebExistence.sharpConst
#print axioms HlsLean.LiebExistence.sharpConst_pos
#print axioms HlsLean.LiebExistence.sharpConst_eq_sSup
#print axioms HlsLean.LiebExistence.abs_pairing_le_sharpConst
#print axioms HlsLean.LiebExistence.abs_pairing_le_pairing_realStar
#print axioms HlsLean.LiebExistence.exists_radial_maximizing_seq
#print axioms HlsLean.LiebExistence.unitPair_dilate
#print axioms HlsLean.LiebExistence.pairing_dilate
#print axioms HlsLean.LiebExistence.exists_median_radius
#print axioms HlsLean.LiebExistence.exists_median_normalized_maximizing_seq
#print axioms HlsLean.LiebExistence.radial_pointwise_decay
#print axioms HlsLean.LiebExistence.radial_helly_selection_pair
#print axioms HlsLean.LiebExistence.cross_inner_outer_le
#print axioms HlsLean.LiebExistence.cross_outer_inner_le
#print axioms HlsLean.LiebExistence.limit_nonvanishing
#print axioms HlsLean.LiebExistence.tendsto_integral_mul_zero_of_ae_zero
#print axioms HlsLean.LiebExistence.two_component_strict_holder
#print axioms HlsLean.LiebExistence.radial_maximizing_seq_compact
#print axioms HlsLean.LiebExistence.radial_maximizing_seq_tight
#print axioms HlsLean.LiebExistence.radial_maximizing_seq_lions_compact
#print axioms HlsLean.LiebExistence.exists_extremal
#print axioms HlsLean.LiebExistence.exists_extremal_hls
#print axioms HlsLean.LiebExistence.physicalOpt_nonempty
#print axioms HlsLean.LiebExistence.path_attained_of_lift
#print axioms HlsLean.LiebExistence.path_attained_of_orbit

