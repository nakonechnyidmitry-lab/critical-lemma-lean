import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.Pochhammer
import HlsLean.StabilityAndSW
import HlsLean.GlobalUniqueness
import Scout4.Scout4
import Scout4.Scout4Clarkson
import Scout4.Scout4Bridges

/-!
# First-Principles Foundations for Stability, Curvature, and Small-Weight Dichotomy

This module discharges the remaining foundational pillars of `HlsLean.StabilityAndSW`
and Theorems 4–6 directly from Mathlib4 and the precompiled `Scout4` libraries,
with zero `sorry` and zero custom axioms:

1. **Spherical/Conformal Overlap (`Section 1`)**:
   Explicit angle-integral construction of `HlsLean.Stability.Overlap n h A` for every `n ≥ 1`
   with **zero residual hypotheses**, yielding the unconditional conformal small-weight dichotomy
   (`Global.small_weight_dichotomy`) as well as Tao's price-coordinate proof of strict unimodality
   and **uniqueness of the positive minimizer** in dimensions `n = 1, 2`.
2. **Linear Response & Tao's 4-Positive-Squares Conformal Hessian (`Section 2`)**:
   Lax–Milgram construction of `HlsLean.Stability.Response` on the normal space `N = (ker A)ᗮ`,
   derivation of coercivity from a normal spectral gap, mode-by-mode Schur-complement/exchange-parity
   decomposition of the 4-parameter conformal-diagonal Hessian into four explicit positive squares,
   and first-principles positivity of the Beta chordal log-variance.
3. **Tao's Single Relaxed Second Variation & Phase Alignment (`Section 3`)**:
   Pointwise complex Mazur cost `b_q`, exact deficit identity, global inverse-Mazur remainder bounds,
   cutoff-based relaxed second-variation `liminf` yielding the exact local Bianchi–Egnell constant
   `min {κ_p, κ_r, L_re, (1 - c₀)/2}`, sharpness recovery bounds, and quantitative `L^2` phase alignment.
4. **Uniform Convexity Extraction & Global Bianchi–Egnell Transfer (`Section 4`)**:
   `L^p` uniform-convexity convergence via `Scout4.Clarkson.uniformConvexSpace`, Brézis–Lieb
   no-splitting lemma, abstract compactness-to-global-stability transfer with `c_glob ≤ c_loc`,
   unit-sphere Mazur bound `B = 8`, and full global Theorem 4 assembly.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology InnerProductSpace

namespace HlsLean.Foundations.StabilityFull

/-! ## Section 1: Explicit Construction of `HlsLean.Stability.Overlap` & Low-Dim Uniqueness -/

section OverlapConstruction

/-- The spherical latitude normalization constant `∫_0^π sin(t)^(n-1) dt`. -/
def sinPowIntegral (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1)

/-- The positive conformal denominator `V(u, t) = cosh u + sinh u * cos t`. -/
def overlapDen (u t : ℝ) : ℝ :=
  Real.cosh u + Real.sinh u * Real.cos t

/-- Its `u`-derivative `V_u(u, t) = sinh u + cosh u * cos t`. -/
def overlapDenDeriv (u t : ℝ) : ℝ :=
  Real.sinh u + Real.cosh u * Real.cos t

/-- Integrand for `h(u)`: `sin(t)^(n-1) * V(u, t)^(-n/2)`. -/
def overlapIntegrand (n : ℕ) (u t : ℝ) : ℝ :=
  Real.sin t ^ (n - 1) * overlapDen u t ^ (-(n : ℝ) / 2)

/-- First `u`-derivative of the integrand. -/
def overlapIntegrand1 (n : ℕ) (u t : ℝ) : ℝ :=
  Real.sin t ^ (n - 1) *
    ((-(n : ℝ) / 2) * overlapDen u t ^ (-(n : ℝ) / 2 - 1) * overlapDenDeriv u t)

/-- Second `u`-derivative of the integrand. -/
def overlapIntegrand2 (n : ℕ) (u t : ℝ) : ℝ :=
  Real.sin t ^ (n - 1) *
    ((-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * overlapDen u t ^ (-(n : ℝ) / 2 - 2) *
        overlapDenDeriv u t ^ 2 +
      (-(n : ℝ) / 2) * overlapDen u t ^ (-(n : ℝ) / 2 - 1) * overlapDen u t)

/-- The explicit conformal spherical overlap function `h(u)`. -/
def overlapH (n : ℕ) (u : ℝ) : ℝ :=
  (sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t

/-- Explicit first derivative `h'(u)`. -/
def overlapH1 (n : ℕ) (u : ℝ) : ℝ :=
  (sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand1 n u t

/-- Explicit second derivative `h''(u)`. -/
def overlapH2 (n : ℕ) (u : ℝ) : ℝ :=
  (sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand2 n u t

/-- Weighted derivative `A(u) = sinh(u)^n * h'(u)`. -/
def overlapA (n : ℕ) (u : ℝ) : ℝ :=
  Real.sinh u ^ n * overlapH1 n u

theorem sinPowIntegral_pos (n : ℕ) : 0 < sinPowIntegral n := by
  simpa [sinPowIntegral] using integral_sin_pow_pos (n := n - 1)

theorem overlapDen_lower (u t : ℝ) : Real.exp (-|u|) ≤ overlapDen u t := by
  unfold overlapDen
  have hcos : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hs : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
    have h1 : -Real.sinh u ≤ Real.sinh u * Real.cos t := by nlinarith
    have h2 : Real.cosh u - Real.sinh u = Real.exp (-u) := Real.cosh_sub_sinh u
    linarith
  · rw [abs_of_nonpos hu, neg_neg]
    have hs : Real.sinh u ≤ 0 := Real.sinh_nonpos_iff.mpr hu
    have h1 : Real.sinh u ≤ Real.sinh u * Real.cos t := by nlinarith
    have h2 : Real.cosh u + Real.sinh u = Real.exp u := Real.cosh_add_sinh u
    linarith

theorem overlapDen_upper (u t : ℝ) : overlapDen u t ≤ Real.exp |u| := by
  unfold overlapDen
  have hcos : -1 ≤ Real.cos t ∧ Real.cos t ≤ 1 := ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hs : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu
    have h1 : Real.sinh u * Real.cos t ≤ Real.sinh u := by nlinarith
    have h2 : Real.cosh u + Real.sinh u = Real.exp u := Real.cosh_add_sinh u
    linarith
  · rw [abs_of_nonpos hu]
    have hs : Real.sinh u ≤ 0 := Real.sinh_nonpos_iff.mpr hu
    have h1 : Real.sinh u * Real.cos t ≤ -Real.sinh u := by nlinarith
    have h2 : Real.cosh u - Real.sinh u = Real.exp (-u) := Real.cosh_sub_sinh u
    linarith

theorem overlapDen_pos (u t : ℝ) : 0 < overlapDen u t :=
  (Real.exp_pos _).trans_le (overlapDen_lower u t)

theorem abs_overlapDenDeriv_le (u t : ℝ) : |overlapDenDeriv u t| ≤ Real.exp |u| := by
  unfold overlapDenDeriv
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hcosh : 0 ≤ Real.cosh u := (Real.cosh_pos u).le
  have htri : |Real.sinh u + Real.cosh u * Real.cos t| ≤ |Real.sinh u| + Real.cosh u := by
    calc |Real.sinh u + Real.cosh u * Real.cos t|
        ≤ |Real.sinh u| + |Real.cosh u * Real.cos t| := abs_add_le _ _
      _ = |Real.sinh u| + Real.cosh u * |Real.cos t| := by
          rw [abs_mul, abs_of_nonneg hcosh]
      _ ≤ |Real.sinh u| + Real.cosh u * 1 := by
          gcongr
      _ = |Real.sinh u| + Real.cosh u := by ring
  refine htri.trans_eq ?_
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu),
      add_comm, Real.cosh_add_sinh]
  · rw [abs_of_nonpos hu, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hu),
      neg_add_eq_sub, Real.cosh_sub_sinh]

private theorem hasDerivAt_overlapDen (u t : ℝ) :
    HasDerivAt (fun x => overlapDen x t) (overlapDenDeriv u t) u := by
  unfold overlapDen overlapDenDeriv
  have h1 : HasDerivAt (fun x => Real.cosh x) (Real.sinh u) u := Real.hasDerivAt_cosh u
  have h2 : HasDerivAt (fun x => Real.sinh x * Real.cos t) (Real.cosh u * Real.cos t) u :=
    (Real.hasDerivAt_sinh u).mul_const (Real.cos t)
  exact h1.add h2

private theorem hasDerivAt_overlapDenDeriv (u t : ℝ) :
    HasDerivAt (fun x => overlapDenDeriv x t) (overlapDen u t) u := by
  unfold overlapDen overlapDenDeriv
  have h1 : HasDerivAt (fun x => Real.sinh x) (Real.cosh u) u := Real.hasDerivAt_sinh u
  have h2 : HasDerivAt (fun x => Real.cosh x * Real.cos t) (Real.sinh u * Real.cos t) u :=
    (Real.hasDerivAt_cosh u).mul_const (Real.cos t)
  exact h1.add h2

private theorem hasDerivAt_overlapIntegrand (n : ℕ) (u t : ℝ) :
    HasDerivAt (fun x => overlapIntegrand n x t) (overlapIntegrand1 n u t) u := by
  unfold overlapIntegrand overlapIntegrand1
  have hd : HasDerivAt (fun x => overlapDen x t ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2) * overlapDen u t ^ (-(n : ℝ) / 2 - 1) * overlapDenDeriv u t) u := by
    refine ((hasDerivAt_overlapDen u t).rpow_const (p := -(n : ℝ) / 2)
      (Or.inl (overlapDen_pos u t).ne')).congr_deriv ?_
    ring
  exact hd.const_mul _

private theorem hasDerivAt_overlapIntegrand1 (n : ℕ) (u t : ℝ) :
    HasDerivAt (fun x => overlapIntegrand1 n x t) (overlapIntegrand2 n u t) u := by
  unfold overlapIntegrand1 overlapIntegrand2
  have hp : HasDerivAt (fun x => overlapDen x t ^ (-(n : ℝ) / 2 - 1))
      ((-(n : ℝ) / 2 - 1) * overlapDen u t ^ (-(n : ℝ) / 2 - 1 - 1) * overlapDenDeriv u t) u := by
    refine ((hasDerivAt_overlapDen u t).rpow_const (p := -(n : ℝ) / 2 - 1)
      (Or.inl (overlapDen_pos u t).ne')).congr_deriv ?_
    ring
  have hprod := (hp.const_mul (-(n : ℝ) / 2)).mul (hasDerivAt_overlapDenDeriv u t)
  have hconst := hprod.const_mul (Real.sin t ^ (n - 1))
  refine hconst.congr_deriv ?_
  have hexp : -(n : ℝ) / 2 - 1 - 1 = -(n : ℝ) / 2 - 2 := by ring
  rw [hexp]
  ring

private theorem continuous_overlapDen (u : ℝ) : Continuous (overlapDen u) := by
  unfold overlapDen; fun_prop

private theorem continuous_overlapDenDeriv (u : ℝ) : Continuous (overlapDenDeriv u) := by
  unfold overlapDenDeriv; fun_prop

private theorem continuous_overlapIntegrand (n : ℕ) (u : ℝ) :
    Continuous (fun t => overlapIntegrand n u t) := by
  unfold overlapIntegrand
  refine (Real.continuous_sin.pow _).mul ?_
  exact (continuous_overlapDen u).rpow_const (fun t => Or.inl (overlapDen_pos u t).ne')

private theorem continuous_overlapIntegrand1 (n : ℕ) (u : ℝ) :
    Continuous (fun t => overlapIntegrand1 n u t) := by
  unfold overlapIntegrand1
  refine (Real.continuous_sin.pow _).mul ?_
  refine (((continuous_overlapDen u).rpow_const
    (fun t => Or.inl (overlapDen_pos u t).ne')).const_mul _).mul (continuous_overlapDenDeriv u)

private theorem continuous_overlapIntegrand2 (n : ℕ) (u : ℝ) :
    Continuous (fun t => overlapIntegrand2 n u t) := by
  unfold overlapIntegrand2
  refine (Real.continuous_sin.pow _).mul ?_
  refine Continuous.add ?_ ?_
  · refine (((continuous_overlapDen u).rpow_const
      (fun t => Or.inl (overlapDen_pos u t).ne')).const_mul _).mul ?_
    exact (continuous_overlapDenDeriv u).pow 2
  · refine (((continuous_overlapDen u).rpow_const
      (fun t => Or.inl (overlapDen_pos u t).ne')).const_mul _).mul (continuous_overlapDen u)

private theorem norm_rpow_neg_le {x c e : ℝ} (hc : 0 < c) (hx : c ≤ x) (he : e ≤ 0) :
    ‖x ^ e‖ ≤ c ^ e := by
  have hxpos : 0 < x := hc.trans_le hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le e)]
  exact Real.rpow_le_rpow_of_nonpos hc hx he

theorem hasDerivAt_overlapH (n : ℕ) (u₀ : ℝ) :
    HasDerivAt (overlapH n) (overlapH1 n u₀) u₀ := by
  unfold overlapH overlapH1
  let R : ℝ := |u₀| + 1
  let M : ℝ := ((n : ℝ) / 2) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) * Real.exp R
  have hball : Metric.ball u₀ 1 ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ zero_lt_one
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := overlapIntegrand n) (F' := overlapIntegrand1 n) (bound := fun _ => M)
    (a := (0 : ℝ)) (b := Real.pi) (μ := volume) hball
    (Filter.Eventually.of_forall fun x =>
      (continuous_overlapIntegrand n x).aestronglyMeasurable)
    ((continuous_overlapIntegrand n u₀).intervalIntegrable 0 Real.pi)
    ((continuous_overlapIntegrand1 n u₀).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t _ x hx => by
      have hxR : |x| ≤ R := by
        have hdist : |x - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        have htri : |x| ≤ |x - u₀| + |u₀| := by
          simpa [sub_add_cancel] using abs_add_le (x - u₀) u₀
        linarith
      have hden : Real.exp (-R) ≤ overlapDen x t :=
        (Real.exp_le_exp.mpr (by linarith)).trans (overlapDen_lower x t)
      have hder : |overlapDenDeriv x t| ≤ Real.exp R :=
        (abs_overlapDenDeriv_le x t).trans (Real.exp_le_exp.mpr hxR)
      have hsin : |Real.sin t ^ (n - 1)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hrp : |overlapDen x t ^ (-(n : ℝ) / 2 - 1)| ≤ Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) := by
        simpa [Real.norm_eq_abs] using
          norm_rpow_neg_le (Real.exp_pos (-R)) hden (by linarith : -(n : ℝ) / 2 - 1 ≤ 0)
      unfold overlapIntegrand1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        show |-(n : ℝ) / 2| = (n : ℝ) / 2 by
          rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]]
      calc |Real.sin t ^ (n - 1)| *
              (((n : ℝ) / 2) * |overlapDen x t ^ (-(n : ℝ) / 2 - 1)| * |overlapDenDeriv x t|)
          ≤ 1 * (((n : ℝ) / 2) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) * Real.exp R) := by
            gcongr
        _ = M := by ring)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun t _ x _ => hasDerivAt_overlapIntegrand n x t)
  exact hmain.2.const_mul (sinPowIntegral n)⁻¹

theorem hasDerivAt_overlapH1 (n : ℕ) (u₀ : ℝ) :
    HasDerivAt (overlapH1 n) (overlapH2 n u₀) u₀ := by
  unfold overlapH1 overlapH2
  let R : ℝ := |u₀| + 1
  let M : ℝ :=
    ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 2) * Real.exp R ^ 2 +
    ((n : ℝ) / 2) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) * Real.exp R
  have hball : Metric.ball u₀ 1 ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ zero_lt_one
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := overlapIntegrand1 n) (F' := overlapIntegrand2 n) (bound := fun _ => M)
    (a := (0 : ℝ)) (b := Real.pi) (μ := volume) hball
    (Filter.Eventually.of_forall fun x =>
      (continuous_overlapIntegrand1 n x).aestronglyMeasurable)
    ((continuous_overlapIntegrand1 n u₀).intervalIntegrable 0 Real.pi)
    ((continuous_overlapIntegrand2 n u₀).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t _ x hx => by
      have hxR : |x| ≤ R := by
        have hdist : |x - u₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        have htri : |x| ≤ |x - u₀| + |u₀| := by
          simpa [sub_add_cancel] using abs_add_le (x - u₀) u₀
        linarith
      have hden_lo : Real.exp (-R) ≤ overlapDen x t :=
        (Real.exp_le_exp.mpr (by linarith)).trans (overlapDen_lower x t)
      have hden_hi : |overlapDen x t| ≤ Real.exp R := by
        rw [abs_of_pos (overlapDen_pos x t)]
        exact (overlapDen_upper x t).trans (Real.exp_le_exp.mpr hxR)
      have hder : |overlapDenDeriv x t| ≤ Real.exp R :=
        (abs_overlapDenDeriv_le x t).trans (Real.exp_le_exp.mpr hxR)
      have hsin : |Real.sin t ^ (n - 1)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hrp1 : |overlapDen x t ^ (-(n : ℝ) / 2 - 1)| ≤ Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) := by
        simpa [Real.norm_eq_abs] using
          norm_rpow_neg_le (Real.exp_pos (-R)) hden_lo (by linarith : -(n : ℝ) / 2 - 1 ≤ 0)
      have hrp2 : |overlapDen x t ^ (-(n : ℝ) / 2 - 2)| ≤ Real.exp (-R) ^ (-(n : ℝ) / 2 - 2) := by
        simpa [Real.norm_eq_abs] using
          norm_rpow_neg_le (Real.exp_pos (-R)) hden_lo (by linarith : -(n : ℝ) / 2 - 2 ≤ 0)
      unfold overlapIntegrand2
      rw [Real.norm_eq_abs, abs_mul]
      have hsum :
          |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * overlapDen x t ^ (-(n : ℝ) / 2 - 2) *
              overlapDenDeriv x t ^ 2 +
            (-(n : ℝ) / 2) * overlapDen x t ^ (-(n : ℝ) / 2 - 1) * overlapDen x t| ≤ M := by
        refine (abs_add_le _ _).trans ?_
        have h1 : |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) * overlapDen x t ^ (-(n : ℝ) / 2 - 2) *
            overlapDenDeriv x t ^ 2| ≤
            ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 2) *
              Real.exp R ^ 2 := by
          have hcoef : |(-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1)| =
              ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) := by
            rw [show (-(n : ℝ) / 2) * (-(n : ℝ) / 2 - 1) = ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) by ring]
            exact abs_of_nonneg (by positivity)
          rw [abs_mul, abs_mul, hcoef, abs_pow]
          have hsq : |overlapDenDeriv x t| ^ 2 ≤ Real.exp R ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hder 2
          gcongr
        have h2 : |(-(n : ℝ) / 2) * overlapDen x t ^ (-(n : ℝ) / 2 - 1) * overlapDen x t| ≤
            ((n : ℝ) / 2) * Real.exp (-R) ^ (-(n : ℝ) / 2 - 1) * Real.exp R := by
          rw [abs_mul, abs_mul,
            show |-(n : ℝ) / 2| = (n : ℝ) / 2 by
              rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]]
          gcongr
        exact add_le_add h1 h2
      have hM : 0 ≤ M := by positivity
      calc |Real.sin t ^ (n - 1)| * _
          ≤ 1 * M := mul_le_mul hsin hsum (abs_nonneg _) zero_le_one
        _ = M := one_mul M)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun t _ x _ => hasDerivAt_overlapIntegrand1 n x t)
  exact hmain.2.const_mul (sinPowIntegral n)⁻¹

/-- The exact angle-derivative identity underlying the radial hyperbolic Laplacian ODE. -/
theorem hasDerivAt_overlap_primitive (n : ℕ) (hn : 0 < n) (u t : ℝ) :
    HasDerivAt
      (fun s => -((n : ℝ) / 2) * (Real.sin s ^ n * overlapDen u s ^ (-(n : ℝ) / 2 - 1)))
      (Real.sinh u * overlapIntegrand2 n u t +
        (n : ℝ) * Real.cosh u * overlapIntegrand1 n u t +
        ((n : ℝ) / 2) ^ 2 * Real.sinh u * overlapIntegrand n u t) t := by
  have hV : 0 < overlapDen u t := overlapDen_pos u t
  have hdV : HasDerivAt (fun s => overlapDen u s) (-Real.sinh u * Real.sin t) t := by
    unfold overlapDen
    have h := ((Real.hasDerivAt_cos t).const_mul (Real.sinh u)).const_add (Real.cosh u)
    exact h.congr_deriv (by ring)
  have hdPow : HasDerivAt (fun s => overlapDen u s ^ (-(n : ℝ) / 2 - 1))
      ((-(n : ℝ) / 2 - 1) * overlapDen u t ^ (-(n : ℝ) / 2 - 1 - 1) *
        (-Real.sinh u * Real.sin t)) t := by
    refine (hdV.rpow_const (p := -(n : ℝ) / 2 - 1) (Or.inl hV.ne')).congr_deriv ?_
    ring
  have hdSin : HasDerivAt (fun s => Real.sin s ^ n) ((n : ℝ) * Real.sin t ^ (n - 1) * Real.cos t) t := by
    refine ((Real.hasDerivAt_sin t).pow n).congr_deriv ?_
    ring
  have hprod : HasDerivAt
      (fun s => -((n : ℝ) / 2) * (Real.sin s ^ n * overlapDen u s ^ (-(n : ℝ) / 2 - 1)))
      (-((n : ℝ) / 2) * (((n : ℝ) * Real.sin t ^ (n - 1) * Real.cos t) *
          overlapDen u t ^ (-(n : ℝ) / 2 - 1) +
        Real.sin t ^ n * ((-(n : ℝ) / 2 - 1) * overlapDen u t ^ (-(n : ℝ) / 2 - 1 - 1) *
          (-Real.sinh u * Real.sin t)))) t :=
    (hdSin.mul hdPow).const_mul (-((n : ℝ) / 2))
  refine hprod.congr_deriv ?_
  -- Express every power of V in terms of V ^ (-n/2 - 2)
  have hpow0 : overlapDen u t ^ (-(n : ℝ) / 2) =
      overlapDen u t ^ 2 * overlapDen u t ^ (-(n : ℝ) / 2 - 2) := by
    rw [← Real.rpow_natCast (overlapDen u t) 2, ← Real.rpow_add hV]
    congr 1; norm_num
  have hpow1 : overlapDen u t ^ (-(n : ℝ) / 2 - 1) =
      overlapDen u t * overlapDen u t ^ (-(n : ℝ) / 2 - 2) := by
    rw [show overlapDen u t * overlapDen u t ^ (-(n : ℝ) / 2 - 2) =
        overlapDen u t ^ (1 : ℝ) * overlapDen u t ^ (-(n : ℝ) / 2 - 2) by simp,
      ← Real.rpow_add hV]
    congr 1; ring
  have hexp : -(n : ℝ) / 2 - 1 - 1 = -(n : ℝ) / 2 - 2 := by ring
  have hsin_pow : Real.sin t ^ n = Real.sin t ^ (n - 1) * Real.sin t := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ]
  -- Hyperbolic + trig identities: V_u^2 - V^2 = -sin^2 t, C*V_u - S*V = cos t
  have hId1 : overlapDenDeriv u t ^ 2 = overlapDen u t ^ 2 - Real.sin t ^ 2 := by
    unfold overlapDenDeriv overlapDen
    have hch := Real.cosh_sq_sub_sinh_sq u
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination (Real.cos t ^ 2 - 1) * hch + hsc
  have hId2 : Real.cosh u * overlapDenDeriv u t - Real.sinh u * overlapDen u t = Real.cos t := by
    unfold overlapDenDeriv overlapDen
    have hch := Real.cosh_sq_sub_sinh_sq u
    linear_combination Real.cos t * hch
  unfold overlapIntegrand overlapIntegrand1 overlapIntegrand2
  rw [hexp, hsin_pow, hpow0, hpow1]
  set k : ℝ := (n : ℝ) / 2
  set S : ℝ := Real.sinh u
  set C : ℝ := Real.cosh u
  set V : ℝ := overlapDen u t
  set Vu : ℝ := overlapDenDeriv u t
  set W : ℝ := V ^ (-(n : ℝ) / 2 - 2)
  set sn : ℝ := Real.sin t ^ (n - 1)
  have h2k : (n : ℝ) = 2 * k := by ring
  have hnk : -(n : ℝ) / 2 = -k := by ring
  rw [hnk, h2k]
  linear_combination
    -S * sn * W * (-k) * (-k - 1) * hId1 +
    (2 * k ^ 2) * sn * V * W * hId2

theorem overlap_ode_integrated (n : ℕ) (hn : 0 < n) (u : ℝ) :
    Real.sinh u * overlapH2 n u + (n : ℝ) * Real.cosh u * overlapH1 n u +
      ((n : ℝ) / 2) ^ 2 * Real.sinh u * overlapH n u = 0 := by
  have hi0 : IntervalIntegrable (overlapIntegrand n u) volume 0 Real.pi :=
    (continuous_overlapIntegrand n u).intervalIntegrable 0 Real.pi
  have hi1 : IntervalIntegrable (overlapIntegrand1 n u) volume 0 Real.pi :=
    (continuous_overlapIntegrand1 n u).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable (overlapIntegrand2 n u) volume 0 Real.pi :=
    (continuous_overlapIntegrand2 n u).intervalIntegrable 0 Real.pi
  have hcomb :
      ∫ t in (0 : ℝ)..Real.pi,
        (Real.sinh u * overlapIntegrand2 n u t +
          (n : ℝ) * Real.cosh u * overlapIntegrand1 n u t +
          ((n : ℝ) / 2) ^ 2 * Real.sinh u * overlapIntegrand n u t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -((n : ℝ) / 2) * (Real.sin s ^ n * overlapDen u s ^ (-(n : ℝ) / 2 - 1)))
      (f' := fun t => Real.sinh u * overlapIntegrand2 n u t +
        (n : ℝ) * Real.cosh u * overlapIntegrand1 n u t +
        ((n : ℝ) / 2) ^ 2 * Real.sinh u * overlapIntegrand n u t)
      (a := (0 : ℝ)) (b := Real.pi)
      (fun t _ => hasDerivAt_overlap_primitive n hn u t)
      (((hi2.const_mul _).add (hi1.const_mul _)).add (hi0.const_mul _))
    rw [hftc, Real.sin_pi, Real.sin_zero, zero_pow hn.ne']
    ring
  unfold overlapH overlapH1 overlapH2
  have hlin :
      ∫ t in (0 : ℝ)..Real.pi,
        (Real.sinh u * overlapIntegrand2 n u t +
          (n : ℝ) * Real.cosh u * overlapIntegrand1 n u t +
          ((n : ℝ) / 2) ^ 2 * Real.sinh u * overlapIntegrand n u t) =
      Real.sinh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand2 n u t) +
        (n : ℝ) * Real.cosh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand1 n u t) +
        ((n : ℝ) / 2) ^ 2 * Real.sinh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t) := by
    rw [intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _)) (hi0.const_mul _),
      intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hlin] at hcomb
  calc Real.sinh u * ((sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand2 n u t) +
        (n : ℝ) * Real.cosh u * ((sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand1 n u t) +
        ((n : ℝ) / 2) ^ 2 * Real.sinh u * ((sinPowIntegral n)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t)
      = (sinPowIntegral n)⁻¹ *
          (Real.sinh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand2 n u t) +
            (n : ℝ) * Real.cosh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand1 n u t) +
            ((n : ℝ) / 2) ^ 2 * Real.sinh u * (∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t)) := by
        ring
    _ = 0 := by rw [hcomb, mul_zero]

theorem hasDerivAt_overlapA (n : ℕ) (hn : 0 < n) (u : ℝ) :
    HasDerivAt (overlapA n) (-((n : ℝ) / 2) ^ 2 * HlsLean.Stability.weight n u * overlapH n u) u := by
  unfold overlapA HlsLean.Stability.weight
  have h1 : HasDerivAt (fun x => Real.sinh x ^ n) ((n : ℝ) * Real.sinh u ^ (n - 1) * Real.cosh u) u := by
    refine ((Real.hasDerivAt_sinh u).pow n).congr_deriv ?_
    ring
  have hprod := h1.mul (hasDerivAt_overlapH1 n u)
  refine hprod.congr_deriv ?_
  have hs : Real.sinh u ^ n = Real.sinh u ^ (n - 1) * Real.sinh u := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ]
  have hode := overlap_ode_integrated n hn u
  rw [hs]
  linear_combination Real.sinh u ^ (n - 1) * hode

theorem overlapH_zero (n : ℕ) : overlapH n 0 = 1 := by
  unfold overlapH overlapIntegrand overlapDen sinPowIntegral
  simp only [Real.cosh_zero, Real.sinh_zero, zero_mul, add_zero, Real.one_rpow, mul_one]
  exact inv_mul_cancel₀ (sinPowIntegral_pos n).ne'

theorem overlapA_zero (n : ℕ) (hn : 0 < n) : overlapA n 0 = 0 := by
  unfold overlapA
  rw [Real.sinh_zero, zero_pow hn.ne', zero_mul]

theorem overlapH_pos (n : ℕ) (u : ℝ) : 0 < overlapH n u := by
  unfold overlapH
  have hD : 0 < sinPowIntegral n := sinPowIntegral_pos n
  have hc : 0 < Real.exp |u| ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hlb : Real.exp |u| ^ (-(n : ℝ) / 2) * sinPowIntegral n ≤
      ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t := by
    unfold sinPowIntegral
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.pi_pos.le
      (((Real.continuous_sin.pow _).const_mul _).intervalIntegrable 0 Real.pi)
      ((continuous_overlapIntegrand n u).intervalIntegrable 0 Real.pi) fun t ht => ?_
    unfold overlapIntegrand
    have hsin : 0 ≤ Real.sin t ^ (n - 1) := pow_nonneg (Real.sin_nonneg_of_mem_Icc ht) _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hrp : Real.exp |u| ^ (-(n : ℝ) / 2) ≤ overlapDen u t ^ (-(n : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (overlapDen_pos u t) (overlapDen_upper u t) (by linarith)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hrp hsin
  have hpos : 0 < ∫ t in (0 : ℝ)..Real.pi, overlapIntegrand n u t :=
    (mul_pos hc hD).trans_le hlb
  exact mul_pos (inv_pos.mpr hD) hpos

/-- **Main Discharge 1:** Complete, zero-hypothesis construction of `HlsLean.Stability.Overlap`
for every dimension `n ≥ 1` directly from Mathlib4 interval integrals. -/
theorem overlap_construct (n : ℕ) (hn : 0 < n) :
    HlsLean.Stability.Overlap n (overlapH n) (overlapA n) where
  dim := hn
  initial := overlapH_zero n
  rest := overlapA_zero n hn
  reg := (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_overlapH n u).continuousAt).continuousOn
  regA := (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_overlapA n hn u).continuousAt).continuousOn
  positive := fun u _ => overlapH_pos n u
  eq1 := fun u hu => by
    have hs : 0 < Real.sinh u ^ n := pow_pos (Real.sinh_pos_iff.mpr hu) n
    refine (hasDerivAt_overlapH n u).congr_deriv ?_
    unfold overlapA HlsLean.Stability.weight
    exact (mul_div_cancel_left₀ (overlapH1 n u) hs.ne').symm
  eq2 := fun u _ => hasDerivAt_overlapA n hn u

/-- **Unconditional Conformal Small-Weight Dichotomy (Theorem 5):**
Directly feeds `overlap_construct` into `HlsLean.Global.small_weight_dichotomy` with 0 hypotheses. -/
theorem conformal_small_weight_dichotomy (n : ℕ) (hn : 0 < n) :
    Tendsto (HlsLean.Stability.slopeQuotient (overlapH n)) (𝓝[>] 0) (𝓝 (HlsLean.Stability.loc n)) ∧
    ((3 ≤ n ∧ IsGLB (HlsLean.Stability.slopeQuotient (overlapH n) '' Ioi 0)
        (HlsLean.Stability.loc n) ∧
        ∀ u, 0 < u → HlsLean.Stability.loc n < HlsLean.Stability.slopeQuotient (overlapH n) u) ∨
     (n ≤ 2 ∧ sInf (HlsLean.Stability.slopeQuotient (overlapH n) '' Ioi 0) <
        HlsLean.Stability.loc n)) :=
  HlsLean.Global.small_weight_dichotomy (overlap_construct n hn)

/-! ### Tao's Price-Coordinate Unimodality & Unique Low-Dimensional Minimizer (`n = 1, 2`) -/

/-- Marginal loss of overlap per unit price `Y(u) = -h'(u) / (log cosh u)' = -h'(u) cosh u / sinh u`. -/
def marginalLoss (n : ℕ) (u : ℝ) : ℝ :=
  -overlapH1 n u * Real.cosh u / Real.sinh u

/-- The weighted flux `Q(u) = (sinh^{n+2} u / cosh^2 u) Y'(u)`. -/
def marginalLossFlux (n : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ) / 2) ^ 2 * (Real.sinh u ^ (n + 1) / Real.cosh u) * overlapH n u +
    ((n : ℝ) + (Real.cosh u ^ 2)⁻¹) * overlapA n u

/-- Auxiliary numerator `G(u) = log(cosh u) * Y(u) - (1 - h(u))`, whose sign controls
the monotonicity of `slopeQuotient (overlapH n)`. -/
def slopeNum (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (Real.cosh u) * marginalLoss n u - (1 - overlapH n u)

theorem overlapA_neg (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) : overlapA n u < 0 := by
  have hanti : StrictAntiOn (overlapA n) (Icc 0 u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_overlapA n hn x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_overlapA n hn x).deriv]
      have h1 : 0 < ((n : ℝ) / 2) ^ 2 := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        positivity
      have h2 : 0 < HlsLean.Stability.weight n x := pow_pos (Real.sinh_pos_iff.mpr hx.1) n
      have h3 : 0 < overlapH n x := overlapH_pos n x
      have hpos := mul_pos (mul_pos h1 h2) h3
      linarith
  have h := hanti (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu
  rwa [overlapA_zero n hn] at h

theorem overlapH1_neg (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) : overlapH1 n u < 0 := by
  have hs : 0 < Real.sinh u ^ n := pow_pos (Real.sinh_pos_iff.mpr hu) n
  have hA : Real.sinh u ^ n * overlapH1 n u < 0 := overlapA_neg n hn hu
  nlinarith

theorem overlapH_lt_one (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) : overlapH n u < 1 := by
  have hanti : StrictAntiOn (overlapH n) (Icc 0 u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_overlapH n x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_overlapH n x).deriv]
      exact overlapH1_neg n hn hx.1
  have h := hanti (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu
  rwa [overlapH_zero n] at h

theorem overlapH1_zero (n : ℕ) (hn : 0 < n) : overlapH1 n 0 = 0 := by
  unfold overlapH1 overlapIntegrand1 overlapDen overlapDenDeriv
  simp only [Real.cosh_zero, Real.sinh_zero, zero_mul, add_zero, zero_add, one_mul, Real.one_rpow,
    mul_one]
  have hprim : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1) * (-(n : ℝ) / 2 * Real.cos t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(1 / 2 : ℝ) * Real.sin t ^ n)
      (f' := fun t => Real.sin t ^ (n - 1) * (-(n : ℝ) / 2 * Real.cos t))
      (a := (0 : ℝ)) (b := Real.pi)
      (fun t _ => by
        refine (((Real.hasDerivAt_sin t).pow n).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        ring)
      (((Real.continuous_sin.pow _).mul
        (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi)
    rw [hftc, Real.sin_pi, Real.sin_zero, zero_pow hn.ne']
    ring
  rw [hprim, mul_zero]

theorem marginalLoss_pos (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) : 0 < marginalLoss n u := by
  unfold marginalLoss
  have h1 : 0 < -overlapH1 n u := neg_pos.mpr (overlapH1_neg n hn hu)
  have h2 : 0 < Real.cosh u := Real.cosh_pos u
  have h3 : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  positivity

theorem hasDerivAt_marginalLossFlux (n : ℕ) (hn : 0 < n) (u : ℝ) :
    HasDerivAt (marginalLossFlux n)
      ((Real.sinh u / Real.cosh u) * (((n : ℝ) / 2) ^ 2 - 2 / Real.cosh u ^ 2) *
        overlapA n u) u := by
  unfold marginalLossFlux
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hd_cf : HasDerivAt (fun x => Real.sinh x ^ (n + 1) / Real.cosh x)
      (Real.sinh u ^ n * ((n : ℝ) + (Real.cosh u ^ 2)⁻¹)) u := by
    have h1 := ((Real.hasDerivAt_sinh u).pow (n + 1)).div (Real.hasDerivAt_cosh u) hc
    refine h1.congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ (Real.sinh u) n]
    field_simp
    linear_combination Real.sinh u ^ n * Real.cosh_sq_sub_sinh_sq u
  have hd_term1 := (hd_cf.const_mul (((n : ℝ) / 2) ^ 2)).mul (hasDerivAt_overlapH n u)
  have hd_coef : HasDerivAt (fun x => (n : ℝ) + (Real.cosh x ^ 2)⁻¹)
      (-2 * Real.sinh u / Real.cosh u ^ 3) u := by
    have h1 := (((Real.hasDerivAt_cosh u).pow 2).inv (pow_ne_zero 2 hc)).const_add (n : ℝ)
    refine h1.congr_deriv ?_
    norm_num
    field_simp
  have hd_term2 := hd_coef.mul (hasDerivAt_overlapA n hn u)
  refine (hd_term1.add hd_term2).congr_deriv ?_
  unfold overlapA HlsLean.Stability.weight
  rw [pow_succ (Real.sinh u) n]
  field_simp
  ring

theorem hasDerivAt_marginalLoss (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (marginalLoss n)
      (marginalLossFlux n u * Real.cosh u ^ 2 / Real.sinh u ^ (n + 2)) u := by
  have hs : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hnum : HasDerivAt (fun x => -overlapH1 n x * Real.cosh x)
      (-overlapH2 n u * Real.cosh u + (-overlapH1 n u) * Real.sinh u) u :=
    ((hasDerivAt_overlapH1 n u).neg).mul (Real.hasDerivAt_cosh u)
  have hq : HasDerivAt (marginalLoss n)
      (((-overlapH2 n u * Real.cosh u + (-overlapH1 n u) * Real.sinh u) * Real.sinh u -
        (-overlapH1 n u * Real.cosh u) * Real.cosh u) / Real.sinh u ^ 2) u :=
    hnum.div (Real.hasDerivAt_sinh u) hs
  refine hq.congr_deriv ?_
  have hode := overlap_ode_integrated n hn u
  have hch := Real.cosh_sq_sub_sinh_sq u
  have hnum_eq :
      ((-overlapH2 n u * Real.cosh u + (-overlapH1 n u) * Real.sinh u) * Real.sinh u -
        (-overlapH1 n u * Real.cosh u) * Real.cosh u) =
      ((n : ℝ) / 2) ^ 2 * Real.sinh u * Real.cosh u * overlapH n u +
        ((n : ℝ) * Real.cosh u ^ 2 + 1) * overlapH1 n u := by
    linear_combination -Real.cosh u * hode + overlapH1 n u * hch
  rw [hnum_eq]
  unfold marginalLossFlux overlapA
  rw [pow_succ (Real.sinh u) (n + 1), pow_succ (Real.sinh u) n]
  field_simp

theorem hasDerivAt_slopeNum (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (slopeNum n)
      (Real.log (Real.cosh u) *
        (marginalLossFlux n u * Real.cosh u ^ 2 / Real.sinh u ^ (n + 2))) u := by
  unfold slopeNum
  have hs : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hlog : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh u / Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).log hc
  have h1 := hlog.mul (hasDerivAt_marginalLoss n hn hu)
  have h2 := (hasDerivAt_overlapH n u).const_sub 1
  refine (h1.sub h2).congr_deriv ?_
  unfold marginalLoss
  field_simp
  ring

theorem hasDerivAt_slopeQuotient_overlap (n : ℕ) (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (HlsLean.Stability.slopeQuotient (overlapH n))
      (-(Real.sinh u / Real.cosh u) * slopeNum n u / (4 * (1 - overlapH n u) ^ 2)) u := by
  unfold HlsLean.Stability.slopeQuotient HlsLean.Stability.shiftCost
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h1h : 1 - overlapH n u ≠ 0 := (sub_pos.mpr (overlapH_lt_one n hn hu)).ne'
  have hlog : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh u / Real.cosh u) u :=
    (Real.hasDerivAt_cosh u).log hc
  have hden : HasDerivAt (fun x => 4 * (1 - overlapH n x)) (4 * (-overlapH1 n u)) u :=
    ((hasDerivAt_overlapH n u).const_sub 1).const_mul 4
  have hq := hlog.div hden (mul_ne_zero four_ne_zero h1h)
  refine hq.congr_deriv ?_
  unfold slopeNum marginalLoss
  have hs : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  field_simp
  ring

private theorem log_cosh_le_sinh {u : ℝ} (hu : 0 ≤ u) : Real.log (Real.cosh u) ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x => Real.sinh x - Real.log (Real.cosh x)) (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · exact (Real.continuous_sinh.sub
        (Real.continuous_cosh.log fun x => (Real.cosh_pos x).ne')).continuousOn
    · intro x _
      exact ((Real.hasDerivAt_sinh x).sub
        ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne')).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun y => Real.sinh y - Real.log (Real.cosh y))
          (Real.cosh x - Real.sinh x / Real.cosh x) x :=
        (Real.hasDerivAt_sinh x).sub ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne')
      rw [hd.deriv]
      have hc := Real.cosh_pos x
      have h1 : Real.sinh x / Real.cosh x ≤ 1 := by
        rw [div_le_one hc]
        have := Real.cosh_sub_sinh x
        have := Real.exp_pos (-x)
        linarith
      linarith [Real.one_le_cosh x]
  have h := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simp only [Real.sinh_zero, Real.cosh_zero, Real.log_one, sub_zero] at h
  linarith

private theorem u_sub_log_two_le_log_cosh (u : ℝ) : u - Real.log 2 ≤ Real.log (Real.cosh u) := by
  have h1 : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-u)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_div (Real.exp_pos u).ne' two_ne_zero, Real.log_exp] at h2

/-- **Uniqueness of the Positive Minimizer in Dimensions `n = 1, 2` (Theorem 5):**
Using Tao's price-coordinate flux identity `(marginalLossFlux n)' = tanh(u) (k^2 - 2/cosh^2 u) A(u)`,
there exists a **unique** `u_* > 0` minimizing `slopeQuotient (overlapH n)` on `(0, ∞)`,
with strict decrease on `(0, u_*]` and strict increase on `[u_*, ∞)`. -/
theorem low_dim_unique_minimizer (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 2) :
    ∃! uStar : ℝ, 0 < uStar ∧
      ∀ u : ℝ, 0 < u → u ≠ uStar →
        HlsLean.Stability.slopeQuotient (overlapH n) uStar <
          HlsLean.Stability.slopeQuotient (overlapH n) u := by
  have hk_pos : 0 < ((n : ℝ) / 2) ^ 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hk_le_one : ((n : ℝ) / 2) ^ 2 ≤ 1 := by
    have : (n : ℝ) ≤ 2 := by exact_mod_cast hn2
    nlinarith
  -- Turning point u₀ where cosh(u₀)^2 = 2 / k^2 > 1
  let c0 : ℝ := Real.sqrt (2 / ((n : ℝ) / 2) ^ 2)
  have hc0_gt_one : 1 < c0 := by
    have h2k : 1 < 2 / ((n : ℝ) / 2) ^ 2 := by
      rw [one_lt_div hk_pos]
      linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 / ((n : ℝ) / 2) ^ 2) := Real.sqrt_lt_sqrt zero_le_one h2k
  let u0 : ℝ := Real.log (c0 + Real.sqrt (c0 ^ 2 - 1))
  have hc0_sq_gt : 1 < c0 ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (c0 ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsum_gt_one : 1 < c0 + Real.sqrt (c0 ^ 2 - 1) := by linarith
  have hu0_pos : 0 < u0 := Real.log_pos hsum_gt_one
  have hcosh_u0 : Real.cosh u0 = c0 := by
    have hpos : 0 < c0 + Real.sqrt (c0 ^ 2 - 1) := zero_lt_one.trans hsum_gt_one
    have hprod : (c0 + Real.sqrt (c0 ^ 2 - 1)) * (c0 - Real.sqrt (c0 ^ 2 - 1)) = 1 := by
      have hsq : Real.sqrt (c0 ^ 2 - 1) ^ 2 = c0 ^ 2 - 1 := Real.sq_sqrt (by linarith)
      nlinarith
    have hinv : (c0 + Real.sqrt (c0 ^ 2 - 1))⁻¹ = c0 - Real.sqrt (c0 ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right hprod
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  have hcosh_u0_sq : Real.cosh u0 ^ 2 = 2 / ((n : ℝ) / 2) ^ 2 := by
    rw [hcosh_u0]
    exact Real.sq_sqrt (by positivity)
  have hQ_cont : Continuous (marginalLossFlux n) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_marginalLossFlux n hn x).continuousAt
  have hQ0 : marginalLossFlux n 0 = 0 := by
    simp [marginalLossFlux, overlapA_zero n hn]
  -- Q strictly increases on [0, u0] and strictly decreases on [u0, ∞)
  have hQ_inc : StrictMonoOn (marginalLossFlux n) (Icc 0 u0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u0) hQ_cont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_marginalLossFlux n hn x).deriv]
    have hch : Real.cosh x < Real.cosh u0 := Real.cosh_strictMonoOn hx.1.le hu0_pos.le hx.2
    have hch_sq : Real.cosh x ^ 2 < 2 / ((n : ℝ) / 2) ^ 2 := by
      rw [← hcosh_u0_sq]
      exact pow_lt_pow_left₀ hch (Real.cosh_pos x).le (by decide)
    have hneg_fac : ((n : ℝ) / 2) ^ 2 - 2 / Real.cosh x ^ 2 < 0 := by
      have h1 : ((n : ℝ) / 2) ^ 2 * Real.cosh x ^ 2 < 2 := (lt_div_iff₀' hk_pos).mp hch_sq
      have h2 : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
      rw [sub_lt_zero, lt_div_iff₀ h2]
      exact h1
    have hth : 0 < Real.sinh x / Real.cosh x :=
      div_pos (Real.sinh_pos_iff.mpr hx.1) (Real.cosh_pos x)
    have hA : overlapA n x < 0 := overlapA_neg n hn hx.1
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hth hneg_fac) hA
  have hQ_dec : StrictAntiOn (marginalLossFlux n) (Ici u0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici u0) hQ_cont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_marginalLossFlux n hn x).deriv]
    have hxpos : 0 < x := hu0_pos.trans hx
    have hch : Real.cosh u0 < Real.cosh x := Real.cosh_strictMonoOn hu0_pos.le hxpos.le hx
    have hch_sq : 2 / ((n : ℝ) / 2) ^ 2 < Real.cosh x ^ 2 := by
      rw [← hcosh_u0_sq]
      exact pow_lt_pow_left₀ hch (Real.cosh_pos u0).le (by decide)
    have hpos_fac : 0 < ((n : ℝ) / 2) ^ 2 - 2 / Real.cosh x ^ 2 := by
      have h1 : 2 < ((n : ℝ) / 2) ^ 2 * Real.cosh x ^ 2 := (div_lt_iff₀' hk_pos).mp hch_sq
      have h2 : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
      rw [sub_pos, div_lt_iff₀ h2]
      exact h1
    have hth : 0 < Real.sinh x / Real.cosh x :=
      div_pos (Real.sinh_pos_iff.mpr hxpos) (Real.cosh_pos x)
    have hA : overlapA n x < 0 := overlapA_neg n hn hxpos
    exact mul_neg_of_pos_of_neg (mul_pos hth hpos_fac) hA
  have hQ_u0_pos : 0 < marginalLossFlux n u0 := by
    rw [← hQ0]
    exact hQ_inc (left_mem_Icc.mpr hu0_pos.le) (right_mem_Icc.mpr hu0_pos.le) hu0_pos
  -- Q must become negative on (u0, ∞), otherwise Y ≥ Y(u0) > 0 forces h(u) < 0
  have hQ_neg_exists : ∃ u_hi > u0, marginalLossFlux n u_hi < 0 := by
    by_contra h
    push Not at h
    have hY_mono : MonotoneOn (marginalLoss n) (Ici u0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici u0) ?_ ?_ ?_
      · exact continuousOn_of_forall_continuousAt fun x hx =>
          (hasDerivAt_marginalLoss n hn (hu0_pos.trans_le hx)).continuousAt
      · intro x hx
        rw [interior_Ici] at hx
        exact (hasDerivAt_marginalLoss n hn (hu0_pos.trans hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hasDerivAt_marginalLoss n hn (hu0_pos.trans hx)).deriv]
        have hQx : 0 ≤ marginalLossFlux n x := h x hx
        have hs : 0 < Real.sinh x ^ (n + 2) := pow_pos (Real.sinh_pos_iff.mpr (hu0_pos.trans hx)) _
        positivity
    let Y0 := marginalLoss n u0
    have hY0 : 0 < Y0 := marginalLoss_pos n hn hu0_pos
    -- Pick u large enough that Y0 * (log(cosh u) - log(cosh u0)) > overlapH n u0
    let u := max (u0 + 1) (Real.log 2 + Real.log (Real.cosh u0) + overlapH n u0 / Y0 + 1)
    have hu_gt : u0 < u := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    -- f(x) = h(x) + Y0 * log(cosh x) is decreasing on [u0, u]
    have hf_anti : AntitoneOn (fun x => overlapH n x + Y0 * Real.log (Real.cosh x)) (Icc u0 u) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u0 u) ?_ ?_ ?_
      · exact continuousOn_of_forall_continuousAt fun x _ =>
          ((hasDerivAt_overlapH n x).add
            (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Y0)).continuousAt
      · intro x _
        exact ((hasDerivAt_overlapH n x).add
          (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Y0)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := hu0_pos.trans hx.1
        have hd : HasDerivAt (fun y => overlapH n y + Y0 * Real.log (Real.cosh y))
            (overlapH1 n x + Y0 * (Real.sinh x / Real.cosh x)) x :=
          (hasDerivAt_overlapH n x).add
            (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Y0)
        rw [hd.deriv]
        have hYx : Y0 ≤ marginalLoss n x := hY_mono self_mem_Ici hx.1.le hx.1.le
        have hth : 0 < Real.sinh x / Real.cosh x :=
          div_pos (Real.sinh_pos_iff.mpr hxpos) (Real.cosh_pos x)
        have heq : overlapH1 n x = -marginalLoss n x * (Real.sinh x / Real.cosh x) := by
          unfold marginalLoss
          have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
          have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hxpos).ne'
          field_simp
        rw [heq]
        nlinarith
    have hle := hf_anti (left_mem_Icc.mpr hu_gt.le) (right_mem_Icc.mpr hu_gt.le) hu_gt.le
    have hlog_big : overlapH n u0 / Y0 < Real.log (Real.cosh u) - Real.log (Real.cosh u0) := by
      have h1 : Real.log 2 + Real.log (Real.cosh u0) + overlapH n u0 / Y0 + 1 ≤ u := le_max_right _ _
      linarith [u_sub_log_two_le_log_cosh u]
    have hmul : overlapH n u0 < Y0 * (Real.log (Real.cosh u) - Real.log (Real.cosh u0)) :=
      (div_lt_iff₀' hY0).mp hlog_big
    linarith [overlapH_pos n u]
  obtain ⟨u_hi, hu_hi_gt, hQ_hi_neg⟩ := hQ_neg_exists
  -- Unique zero u1 > u0 of Q
  have h0_mem : (0 : ℝ) ∈ Icc (marginalLossFlux n u_hi) (marginalLossFlux n u0) :=
    ⟨hQ_hi_neg.le, hQ_u0_pos.le⟩
  obtain ⟨u1, hu1_mem, hQ_u1⟩ := intermediate_value_Icc' hu_hi_gt.le
    (hQ_cont.continuousOn.mono (subset_univ _)) h0_mem
  have hu1_gt_u0 : u0 < u1 := lt_of_le_of_ne hu1_mem.1 fun heq => by
    rw [← heq] at hQ_u1; linarith
  have hu1_pos : 0 < u1 := hu0_pos.trans hu1_gt_u0
  have hQ_pos_lt : ∀ x, 0 < x → x < u1 → 0 < marginalLossFlux n x := by
    intro x hx hxu1
    rcases le_or_gt x u0 with hle | hgt
    · rw [← hQ0]
      exact hQ_inc (left_mem_Icc.mpr hu0_pos.le) ⟨hx.le, hle⟩ hx
    · rw [← hQ_u1]
      exact hQ_dec hgt.le hu1_gt_u0.le hxu1
  have hQ_neg_gt : ∀ x, u1 < x → marginalLossFlux n x < 0 := by
    intro x hx
    rw [← hQ_u1]
    exact hQ_dec hu1_gt_u0.le (hu1_gt_u0.le.trans hx.le) hx
  -- Now study G = slopeNum n on (0, ∞): G'(u) has the exact sign of Q(u)!
  have hG_cont : ContinuousOn (slopeNum n) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun x hx => (hasDerivAt_slopeNum n hn hx).continuousAt
  have hG_inc : StrictMonoOn (slopeNum n) (Ioc 0 u1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 u1) (hG_cont.mono Ioc_subset_Ioi_self) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_slopeNum n hn hx.1).deriv]
    have hlog : 0 < Real.log (Real.cosh x) := Real.log_pos (Real.one_lt_cosh.mpr hx.1.ne')
    have hQx : 0 < marginalLossFlux n x := hQ_pos_lt x hx.1 hx.2
    have hch : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
    have hsh : 0 < Real.sinh x ^ (n + 2) := pow_pos (Real.sinh_pos_iff.mpr hx.1) _
    positivity
  have hG_dec : StrictAntiOn (slopeNum n) (Ici u1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici u1)
      (hG_cont.mono fun x hx => hu1_pos.trans_le hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hu1_pos.trans hx
    rw [(hasDerivAt_slopeNum n hn hxpos).deriv]
    have hlog : 0 < Real.log (Real.cosh x) := Real.log_pos (Real.one_lt_cosh.mpr hxpos.ne')
    have hQx : marginalLossFlux n x < 0 := hQ_neg_gt x hx
    have hch : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
    have hsh : 0 < Real.sinh x ^ (n + 2) := pow_pos (Real.sinh_pos_iff.mpr hxpos) _
    have hdiv : marginalLossFlux n x * Real.cosh x ^ 2 / Real.sinh x ^ (n + 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQx hch) hsh
    exact mul_neg_of_pos_of_neg hlog hdiv
  -- G(x) → 0 as x → 0⁺, so G(x) > 0 on (0, u1]
  have hG_tendsto_zero : Tendsto (slopeNum n) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x => 1 - overlapH n x) (𝓝[>] 0) (𝓝 0) := by
      have hc := (hasDerivAt_overlapH n 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [overlapH_zero n] using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    have h2 : Tendsto (fun x => Real.log (Real.cosh x) * marginalLoss n x) (𝓝[>] 0) (𝓝 0) := by
      have hH1 : Tendsto (fun x => -overlapH1 n x * Real.cosh x) (𝓝[>] 0) (𝓝 0) := by
        have hc1 := (hasDerivAt_overlapH1 n 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have hc2 := Real.continuous_cosh.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [overlapH1_zero n hn] using hc1.neg.mul hc2
      refine squeeze_zero_norm' ?_ (by simpa using hH1.norm)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hpos : 0 ≤ Real.log (Real.cosh x) * marginalLoss n x :=
        mul_nonneg (Real.log_nonneg (Real.one_le_cosh x)) (marginalLoss_pos n hn hx).le
      rw [Real.norm_of_nonneg hpos, abs_of_neg (overlapH1_neg n hn hx),
        abs_of_pos (Real.cosh_pos x)]
      unfold marginalLoss
      rw [mul_div_left_comm]
      have hrat : Real.log (Real.cosh x) / Real.sinh x ≤ 1 :=
        (div_le_one (Real.sinh_pos_iff.mpr hx)).mpr (log_cosh_le_sinh hx.le)
      have hH1_pos : 0 ≤ -overlapH1 n x * Real.cosh x :=
        mul_nonneg (neg_nonneg.mpr (overlapH1_neg n hn hx).le) (Real.cosh_pos x).le
      nlinarith
    show Tendsto (fun x => Real.log (Real.cosh x) * marginalLoss n x - (1 - overlapH n x))
      (𝓝[>] 0) (𝓝 0)
    simpa using h2.sub h1
  have hG_pos_le : ∀ x, 0 < x → x ≤ u1 → 0 < slopeNum n x := by
    intro x hx hxu1
    have hx2 : 0 < x / 2 := half_pos hx
    have hge2 : 0 ≤ slopeNum n (x / 2) := by
      refine le_of_tendsto hG_tendsto_zero ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
      exact (hG_inc ⟨hy.1, hy.2.le.trans ((half_lt_self hx).le.trans hxu1)⟩
        ⟨hx2, (half_lt_self hx).le.trans hxu1⟩ hy.2).le
    exact hge2.trans_lt (hG_inc ⟨hx2, (half_lt_self hx).le.trans hxu1⟩ ⟨hx, hxu1⟩ (half_lt_self hx))
  -- G(u) < 0 for large u > u1 using Y decreasing on [u1, ∞)
  have hY_anti : AntitoneOn (marginalLoss n) (Ici u1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici u1) ?_ ?_ ?_
    · exact continuousOn_of_forall_continuousAt fun x hx =>
        (hasDerivAt_marginalLoss n hn (hu1_pos.trans_le hx)).continuousAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_marginalLoss n hn (hu1_pos.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxpos : 0 < x := hu1_pos.trans hx
      rw [(hasDerivAt_marginalLoss n hn hxpos).deriv]
      have hQx : marginalLossFlux n x < 0 := hQ_neg_gt x hx
      have hch : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
      have hsh : 0 < Real.sinh x ^ (n + 2) := pow_pos (Real.sinh_pos_iff.mpr hxpos) _
      exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hQx hch) hsh).le
  have hG_neg_exists : ∃ u_big > u1, slopeNum n u_big < 0 := by
    have h1h1 : 0 < 1 - overlapH n u1 := sub_pos.mpr (overlapH_lt_one n hn hu1_pos)
    let L1 := Real.log (Real.cosh u1)
    let u_big := max (u1 + 1) (Real.log 2 + L1 + L1 / (1 - overlapH n u1) + 1)
    have hu_gt : u1 < u_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨u_big, hu_gt, ?_⟩
    -- On [u1, u_big], Y(x) ≥ Y(u_big), so h(x) + Y(u_big) * log(cosh x) is decreasing
    let Yu := marginalLoss n u_big
    have hf_anti : AntitoneOn (fun x => overlapH n x + Yu * Real.log (Real.cosh x)) (Icc u1 u_big) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u1 u_big) ?_ ?_ ?_
      · exact continuousOn_of_forall_continuousAt fun x _ =>
          ((hasDerivAt_overlapH n x).add
            (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Yu)).continuousAt
      · intro x _
        exact ((hasDerivAt_overlapH n x).add
          (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Yu)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := hu1_pos.trans hx.1
        have hd : HasDerivAt (fun y => overlapH n y + Yu * Real.log (Real.cosh y))
            (overlapH1 n x + Yu * (Real.sinh x / Real.cosh x)) x :=
          (hasDerivAt_overlapH n x).add
            (((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').const_mul Yu)
        rw [hd.deriv]
        have hYx : Yu ≤ marginalLoss n x := hY_anti hx.1.le hu_gt.le hx.2.le
        have hth : 0 < Real.sinh x / Real.cosh x :=
          div_pos (Real.sinh_pos_iff.mpr hxpos) (Real.cosh_pos x)
        have heq : overlapH1 n x = -marginalLoss n x * (Real.sinh x / Real.cosh x) := by
          unfold marginalLoss
          have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
          have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hxpos).ne'
          field_simp
        rw [heq]
        nlinarith
    have hle := hf_anti (left_mem_Icc.mpr hu_gt.le) (right_mem_Icc.mpr hu_gt.le) hu_gt.le
    -- hle: h(u_big) + Yu * log(cosh u_big) ≤ h(u1) + Yu * L1
    have hL_diff : L1 / (1 - overlapH n u1) < Real.log (Real.cosh u_big) - L1 := by
      have h1 : Real.log 2 + L1 + L1 / (1 - overlapH n u1) + 1 ≤ u_big := le_max_right _ _
      linarith [u_sub_log_two_le_log_cosh u_big]
    have hL_diff_pos : 0 < Real.log (Real.cosh u_big) - L1 := by
      have hL1_nn : 0 ≤ L1 := Real.log_nonneg (Real.one_le_cosh u1)
      have : 0 ≤ L1 / (1 - overlapH n u1) := div_nonneg hL1_nn h1h1.le
      linarith
    -- From hle and h(u_big) > 0, Yu * (log(cosh u_big) - L1) ≤ h(u1) - h(u_big) < 1
    have hYu_bd : Yu * (Real.log (Real.cosh u_big) - L1) < 1 := by
      have := overlapH_pos n u_big
      have := overlapH_lt_one n hn hu1_pos
      linarith
    have hYu_L1 : Yu * L1 < 1 - overlapH n u1 := by
      have hYu_pos : 0 < Yu := marginalLoss_pos n hn (hu1_pos.trans hu_gt)
      have h1 : Yu * (L1 / (1 - overlapH n u1)) < 1 := by
        have := mul_lt_mul_of_pos_left hL_diff hYu_pos
        linarith
      rw [← mul_div_assoc, div_lt_one h1h1] at h1
      exact h1
    unfold slopeNum
    linarith
  obtain ⟨u_big, hu_big_gt, hG_big_neg⟩ := hG_neg_exists
  -- Unique zero uStar > u1 of G
  have hG_u1_pos : 0 < slopeNum n u1 := hG_pos_le u1 hu1_pos le_rfl
  obtain ⟨uStar, huStar_mem, hG_uStar⟩ := intermediate_value_Icc' hu_big_gt.le
    (hG_cont.mono fun x hx => hu1_pos.trans_le hx.1) ⟨hG_big_neg.le, hG_u1_pos.le⟩
  have huStar_gt_u1 : u1 < uStar := lt_of_le_of_ne huStar_mem.1 fun heq => by
    rw [← heq] at hG_uStar; linarith
  have huStar_pos : 0 < uStar := hu1_pos.trans huStar_gt_u1
  have hG_pos_lt : ∀ x, 0 < x → x < uStar → 0 < slopeNum n x := by
    intro x hx hxu
    rcases le_or_gt x u1 with hle | hgt
    · exact hG_pos_le x hx hle
    · rw [← hG_uStar]
      exact hG_dec hgt.le huStar_gt_u1.le hxu
  have hG_neg_gt : ∀ x, uStar < x → slopeNum n x < 0 := by
    intro x hx
    rw [← hG_uStar]
    exact hG_dec huStar_gt_u1.le (huStar_gt_u1.le.trans hx.le) hx
  -- slopeQuotient (overlapH n) strictly decreases on (0, uStar] and strictly increases on [uStar, ∞)
  have hQ_cont_sq : ContinuousOn (HlsLean.Stability.slopeQuotient (overlapH n)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun x hx =>
      (hasDerivAt_slopeQuotient_overlap n hn hx).continuousAt
  have hsq_dec : StrictAntiOn (HlsLean.Stability.slopeQuotient (overlapH n)) (Ioc 0 uStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 uStar)
      (hQ_cont_sq.mono Ioc_subset_Ioi_self) fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_slopeQuotient_overlap n hn hx.1).deriv]
    have hth : 0 < Real.sinh x / Real.cosh x :=
      div_pos (Real.sinh_pos_iff.mpr hx.1) (Real.cosh_pos x)
    have hGx : 0 < slopeNum n x := hG_pos_lt x hx.1 hx.2
    have hden : 0 < 4 * (1 - overlapH n x) ^ 2 :=
      mul_pos four_pos (sq_pos_of_pos (sub_pos.mpr (overlapH_lt_one n hn hx.1)))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hth) hGx) hden
  have hsq_inc : StrictMonoOn (HlsLean.Stability.slopeQuotient (overlapH n)) (Ici uStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici uStar)
      (hQ_cont_sq.mono fun x hx => huStar_pos.trans_le hx) fun x hx => ?_
    rw [interior_Ici] at hx
    have hxpos : 0 < x := huStar_pos.trans hx
    rw [(hasDerivAt_slopeQuotient_overlap n hn hxpos).deriv]
    have hth : 0 < Real.sinh x / Real.cosh x :=
      div_pos (Real.sinh_pos_iff.mpr hxpos) (Real.cosh_pos x)
    have hGx : slopeNum n x < 0 := hG_neg_gt x hx
    have hden : 0 < 4 * (1 - overlapH n x) ^ 2 :=
      mul_pos four_pos (sq_pos_of_pos (sub_pos.mpr (overlapH_lt_one n hn hxpos)))
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hth) hGx) hden
  refine ⟨uStar, ⟨huStar_pos, fun u hu hne => ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsq_dec ⟨hu, hlt.le⟩ ⟨huStar_pos, le_rfl⟩ hlt
    · exact hsq_inc self_mem_Ici hgt.le hgt
  · rintro v ⟨hv, hmin⟩
    by_contra hne
    have h1 := hmin uStar huStar_pos (Ne.symm hne)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 := hsq_dec ⟨hv, hlt.le⟩ ⟨huStar_pos, le_rfl⟩ hlt
      linarith
    · have h2 := hsq_inc self_mem_Ici hgt.le hgt
      linarith

end OverlapConstruction

/-! ## Section 2: `HlsLean.Stability.Response` via Lax–Milgram & Tao's 4-Positive-Squares Hessian -/

section LinearResponse

set_option maxSynthPendingDepth 6

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Centered `L^2` function packaged as an element of `Lp ℝ 2 μ`. -/
def centeredLp {Z : X → ℝ} (hz : MemLp Z 2 μ) : Lp ℝ 2 μ :=
  (hz.sub (memLp_const (∫ t, Z t ∂μ))).toLp (HlsLean.Stability.centered μ Z)

theorem centeredLp_coeFn {Z : X → ℝ} (hz : MemLp Z 2 μ) :
    (centeredLp hz : X → ℝ) =ᵐ[μ] HlsLean.Stability.centered μ Z :=
  MemLp.coeFn_toLp _

omit [IsProbabilityMeasure μ] in
theorem inner_Lp_eq_corr (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫_ℝ = HlsLean.Stability.corr μ f g := by
  rw [L2.inner_def]
  unfold HlsLean.Stability.corr
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact mul_comm _ _

omit [IsProbabilityMeasure μ] in
theorem norm_sq_Lp_eq_corr (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = HlsLean.Stability.corr μ f f := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_eq_corr]

variable (M₁ M₂ : Submodule ℝ (Lp ℝ 2 μ)) [CompleteSpace M₁] [CompleteSpace M₂]

/-- Projection from the Hilbert direct sum `WithLp 2 (↥M₁ × ↥M₂)` to the first marginal in `L^2(μ)`. -/
def fstL2 : WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] Lp ℝ 2 μ :=
  M₁.subtypeL.comp (WithLp.fstL 2 ℝ ↥M₁ ↥M₂)

/-- Projection from the Hilbert direct sum `WithLp 2 (↥M₁ × ↥M₂)` to the second marginal in `L^2(μ)`. -/
def sndL2 : WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] Lp ℝ 2 μ :=
  M₂.subtypeL.comp (WithLp.sndL 2 ℝ ↥M₁ ↥M₂)

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
@[simp] theorem fstL2_apply (u : WithLp 2 (↥M₁ × ↥M₂)) :
    fstL2 M₁ M₂ u = (u.ofLp.1 : Lp ℝ 2 μ) := rfl

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
@[simp] theorem sndL2_apply (u : WithLp 2 (↥M₁ × ↥M₂)) :
    sndL2 M₁ M₂ u = (u.ofLp.2 : Lp ℝ 2 μ) := rfl

/-- Tao's score-mixing operator `T(h, k) = θ h + η k` into `L^2(μ)`. -/
def responseMix (θ η : ℝ) : WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] Lp ℝ 2 μ :=
  θ • fstL2 M₁ M₂ + η • sndL2 M₁ M₂

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
@[simp] theorem responseMix_apply (θ η : ℝ) (u : WithLp 2 (↥M₁ × ↥M₂)) :
    responseMix M₁ M₂ θ η u = θ • (u.ofLp.1 : Lp ℝ 2 μ) + η • (u.ofLp.2 : Lp ℝ 2 μ) := rfl

/-- The continuous symmetric bilinear form `B = D - T* T` on the centered marginal Hilbert sum:
`B((h₁, k₁), (h₂, k₂)) = θ(1-θ)⟪h₁, h₂⟫ + η(1-η)⟪k₁, k₂⟫ - θη(⟪h₁, k₂⟫ + ⟪k₁, h₂⟫)`. -/
def responseBilin (θ η : ℝ) :
    WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] ℝ :=
  (θ * (1 - θ)) • (innerSL ℝ).bilinearComp (fstL2 M₁ M₂) (fstL2 M₁ M₂) +
  (η * (1 - η)) • (innerSL ℝ).bilinearComp (sndL2 M₁ M₂) (sndL2 M₁ M₂) -
  (θ * η) • ((innerSL ℝ).bilinearComp (fstL2 M₁ M₂) (sndL2 M₁ M₂) +
             (innerSL ℝ).bilinearComp (sndL2 M₁ M₂) (fstL2 M₁ M₂))

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
theorem responseBilin_apply (θ η : ℝ) (u v : WithLp 2 (↥M₁ × ↥M₂)) :
    responseBilin M₁ M₂ θ η u v =
      θ * (1 - θ) * ⟪(u.ofLp.1 : Lp ℝ 2 μ), (v.ofLp.1 : Lp ℝ 2 μ)⟫_ℝ +
      η * (1 - η) * ⟪(u.ofLp.2 : Lp ℝ 2 μ), (v.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ -
      θ * η * (⟪(u.ofLp.1 : Lp ℝ 2 μ), (v.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ +
               ⟪(u.ofLp.2 : Lp ℝ 2 μ), (v.ofLp.1 : Lp ℝ 2 μ)⟫_ℝ) := by
  simp only [responseBilin, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    fstL2_apply, sndL2_apply, smul_eq_mul]

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
theorem responseBilin_symm (θ η : ℝ) (u v : WithLp 2 (↥M₁ × ↥M₂)) :
    responseBilin M₁ M₂ θ η u v = responseBilin M₁ M₂ θ η v u := by
  simp only [responseBilin_apply]
  rw [real_inner_comm (u.ofLp.1 : Lp ℝ 2 μ) (v.ofLp.1 : Lp ℝ 2 μ),
    real_inner_comm (u.ofLp.2 : Lp ℝ 2 μ) (v.ofLp.2 : Lp ℝ 2 μ),
    real_inner_comm (u.ofLp.1 : Lp ℝ 2 μ) (v.ofLp.2 : Lp ℝ 2 μ),
    real_inner_comm (u.ofLp.2 : Lp ℝ 2 μ) (v.ofLp.1 : Lp ℝ 2 μ)]
  ring

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
theorem responseBilin_self (θ η : ℝ) (u : WithLp 2 (↥M₁ × ↥M₂)) :
    responseBilin M₁ M₂ θ η u u =
      θ * (1 - θ) * ‖(u.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2 +
      η * (1 - η) * ‖(u.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2 -
      2 * θ * η * ⟪(u.ofLp.1 : Lp ℝ 2 μ), (u.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ := by
  rw [responseBilin_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (u.ofLp.2 : Lp ℝ 2 μ) (u.ofLp.1 : Lp ℝ 2 μ)]
  ring

/-- The Riesz operator `A = D - T* T` representing `responseBilin`. -/
def responseOp (θ η : ℝ) :
    WithLp 2 (↥M₁ × ↥M₂) →L[ℝ] WithLp 2 (↥M₁ × ↥M₂) :=
  InnerProductSpace.continuousLinearMapOfBilin (responseBilin M₁ M₂ θ η)

omit [IsProbabilityMeasure μ] in
theorem responseOp_inner (θ η : ℝ) (u v : WithLp 2 (↥M₁ × ↥M₂)) :
    ⟪responseOp M₁ M₂ θ η u, v⟫_ℝ = responseBilin M₁ M₂ θ η u v :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (responseBilin M₁ M₂ θ η) u v

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
/-- Positive semidefiniteness of `B = D - T* T` from the full centered operator bound
`θ η ⟪h, k⟫² ≤ (1 - θ)(1 - η) ‖h‖² ‖k‖²`. -/
theorem responseBilin_nonneg {θ η : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hspec : ∀ (h : M₁) (k : M₂),
      θ * η * ⟪(h : Lp ℝ 2 μ), (k : Lp ℝ 2 μ)⟫_ℝ ^ 2 ≤
        (1 - θ) * (1 - η) * ‖(h : Lp ℝ 2 μ)‖ ^ 2 * ‖(k : Lp ℝ 2 μ)‖ ^ 2)
    (u : WithLp 2 (↥M₁ × ↥M₂)) :
    0 ≤ responseBilin M₁ M₂ θ η u u := by
  rw [responseBilin_self]
  have h1 : 0 ≤ θ * (1 - θ) * ‖(u.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hθ.1.le (sub_pos.mpr hθ.2).le) (sq_nonneg _)
  have h2 : 0 ≤ η * (1 - η) * ‖(u.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hη.1.le (sub_pos.mpr hη.2).le) (sq_nonneg _)
  have hsq : (θ * η * ⟪(u.ofLp.1 : Lp ℝ 2 μ), (u.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ) ^ 2 ≤
      (θ * (1 - θ) * ‖(u.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2) *
        (η * (1 - η) * ‖(u.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2) := by
    have hsp := mul_le_mul_of_nonneg_left (hspec u.ofLp.1 u.ofLp.2) (mul_pos hθ.1 hη.1).le
    have hL : (θ * η * ⟪(u.ofLp.1 : Lp ℝ 2 μ), (u.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ) ^ 2 =
        θ * η * (θ * η * ⟪(u.ofLp.1 : Lp ℝ 2 μ), (u.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ ^ 2) := by ring
    have hR : (θ * (1 - θ) * ‖(u.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2) *
          (η * (1 - η) * ‖(u.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2) =
        θ * η * ((1 - θ) * (1 - η) * ‖(u.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2 *
          ‖(u.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2) := by ring
    linarith
  have hb := HlsLean.Stability.block_nonnegative h1 h2 hsq 1 1
  unfold HlsLean.Stability.block at hb
  linarith

omit [IsProbabilityMeasure μ] in
/-- For a positive semidefinite symmetric form, the kernel of `A` coincides with the zero set
of the quadratic form `B u u = 0`. -/
theorem mem_ker_responseOp_iff {θ η : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hspec : ∀ (h : M₁) (k : M₂),
      θ * η * ⟪(h : Lp ℝ 2 μ), (k : Lp ℝ 2 μ)⟫_ℝ ^ 2 ≤
        (1 - θ) * (1 - η) * ‖(h : Lp ℝ 2 μ)‖ ^ 2 * ‖(k : Lp ℝ 2 μ)‖ ^ 2)
    (u : WithLp 2 (↥M₁ × ↥M₂)) :
    u ∈ LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap ↔ responseBilin M₁ M₂ θ η u u = 0 := by
  constructor
  · intro hu
    rw [← responseOp_inner]
    have h0 : responseOp M₁ M₂ θ η u = 0 := hu
    rw [h0, inner_zero_left]
  · intro hu
    change responseOp M₁ M₂ θ η u = 0
    refine ext_inner_right ℝ fun v => ?_
    rw [responseOp_inner, inner_zero_left]
    by_contra hne
    let a := responseBilin M₁ M₂ θ η v v
    let b := responseBilin M₁ M₂ θ η u v
    have ha : 0 ≤ a := responseBilin_nonneg M₁ M₂ hθ hη hspec v
    have hden : 0 < a + 1 := by linarith
    let t : ℝ := -b / (a + 1)
    have hnn := responseBilin_nonneg M₁ M₂ hθ hη hspec (u + t • v)
    have hexp : responseBilin M₁ M₂ θ η (u + t • v) (u + t • v) =
        responseBilin M₁ M₂ θ η u u + 2 * t * b + t ^ 2 * a := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [responseBilin_symm M₁ M₂ θ η v u]
      dsimp only [a, b]
      ring
    rw [hexp, hu, zero_add] at hnn
    have hneg : 2 * t * b + t ^ 2 * a < 0 := by
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hval : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
        dsimp [t]; field_simp; ring
      rw [hval]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb2 (by linarith))) (sq_pos_of_pos hden)
    linarith

omit [IsProbabilityMeasure μ] [CompleteSpace M₁] [CompleteSpace M₂] in
/-- Derivation of normal coercivity `IsCoercive` from a spectral gap `σ < c₀ = √((1-θ)(1-η)/(θη))`
on a subspace `N` of the centered marginal space. -/
theorem isCoercive_of_spectral_gap {θ η σ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hσ : θ * η * σ ^ 2 < (1 - θ) * (1 - η))
    (N : Submodule ℝ (WithLp 2 (↥M₁ × ↥M₂)))
    (hgap : ∀ u : N,
      |⟪(u.1.ofLp.1 : Lp ℝ 2 μ), (u.1.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ| ≤
        σ * ‖(u.1.ofLp.1 : Lp ℝ 2 μ)‖ * ‖(u.1.ofLp.2 : Lp ℝ 2 μ)‖) :
    IsCoercive ((responseBilin M₁ M₂ θ η).bilinearComp N.subtypeL N.subtypeL) := by
  let a := θ * (1 - θ)
  let b := η * (1 - η)
  let c := θ * η * σ
  have ha : 0 < a := mul_pos hθ.1 (sub_pos.mpr hθ.2)
  have hb : 0 < b := mul_pos hη.1 (sub_pos.mpr hη.2)
  have hc : c ^ 2 < a * b := by
    have := mul_lt_mul_of_pos_left hσ (mul_pos hθ.1 hη.1)
    dsimp [a, b, c]
    linarith [show (θ * η * σ) ^ 2 = θ * η * (θ * η * σ ^ 2) by ring,
      show θ * (1 - θ) * (η * (1 - η)) = θ * η * ((1 - θ) * (1 - η)) by ring]
  refine ⟨HlsLean.Stability.lowerRoot a b c, HlsLean.Stability.root_pos ha hb hc, fun u => ?_⟩
  rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    responseBilin_self]
  have hnorm : ‖u‖ * ‖u‖ = ‖(u.1.ofLp.1 : Lp ℝ 2 μ)‖ ^ 2 + ‖(u.1.ofLp.2 : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [← sq]
    exact WithLp.prod_norm_sq_eq_of_L2 u.1
  rw [mul_assoc, hnorm]
  have hbl := HlsLean.Stability.block_le a b c ‖(u.1.ofLp.1 : Lp ℝ 2 μ)‖ ‖(u.1.ofLp.2 : Lp ℝ 2 μ)‖
  unfold HlsLean.Stability.block at hbl
  have hcross : ⟪(u.1.ofLp.1 : Lp ℝ 2 μ), (u.1.ofLp.2 : Lp ℝ 2 μ)⟫_ℝ ≤
      σ * ‖(u.1.ofLp.1 : Lp ℝ 2 μ)‖ * ‖(u.1.ofLp.2 : Lp ℝ 2 μ)‖ :=
    (le_abs_self _).trans (hgap u)
  have h2 : 0 ≤ 2 * θ * η := mul_nonneg (mul_nonneg zero_le_two hθ.1.le) hη.1.le
  have hmul := mul_le_mul_of_nonneg_left hcross h2
  dsimp only [a, b, c] at hbl ⊢
  linarith

/-- **Main Discharge 2 (Lax–Milgram Construction of `HlsLean.Stability.Response`):**
Given the full centered spectral bound, coercivity of `B = D - T* T` on the normal space
`N = (ker A)ᗮ`, and Fredholm solvability (`T* Z° ⊥ ker A`), Lax–Milgram uniquely solves
the normal response equation `A X = T* Z°`, extends the test to all of `M₁ × M₂`, and
constructs a verified `HlsLean.Stability.Response μ Z H K θ η` together with the exact
Schur-complement Hessian formula `⟨Z°, S⟩ = Var(Z) + B(X, X)`. -/
theorem exists_response_of_laxMilgram {θ η : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hη : η ∈ Ioo (0 : ℝ) 1)
    (hspec : ∀ (h : M₁) (k : M₂),
      θ * η * ⟪(h : Lp ℝ 2 μ), (k : Lp ℝ 2 μ)⟫_ℝ ^ 2 ≤
        (1 - θ) * (1 - η) * ‖(h : Lp ℝ 2 μ)‖ ^ 2 * ‖(k : Lp ℝ 2 μ)‖ ^ 2)
    (hcoerc : IsCoercive
      ((responseBilin M₁ M₂ θ η).bilinearComp
        (LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap)ᗮ.subtypeL
        (LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap)ᗮ.subtypeL))
    {Z : X → ℝ} (hz : MemLp Z 2 μ)
    (hsolv : ∀ v ∈ LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap,
      ⟪centeredLp hz, responseMix M₁ M₂ θ η v⟫_ℝ = 0) :
    ∃ (H K : X → ℝ) (xN : (LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap)ᗮ),
      H = (xN.1.ofLp.1 : Lp ℝ 2 μ) ∧
      K = (xN.1.ofLp.2 : Lp ℝ 2 μ) ∧
      HlsLean.Stability.Response μ Z H K θ η ∧
      (∀ v : WithLp 2 (↥M₁ × ↥M₂),
        responseBilin M₁ M₂ θ η xN.1 v = ⟪centeredLp hz, responseMix M₁ M₂ θ η v⟫_ℝ) ∧
      HlsLean.Stability.corr μ (HlsLean.Stability.centered μ Z)
          (HlsLean.Stability.score μ Z H K θ η) =
        HlsLean.Stability.variance μ Z + responseBilin M₁ M₂ θ η xN.1 xN.1 := by
  let Ksub := LinearMap.ker (responseOp M₁ M₂ θ η).toLinearMap
  have hKclosed : IsClosed (Ksub : Set (WithLp 2 (↥M₁ × ↥M₂))) :=
    isClosed_singleton.preimage (responseOp M₁ M₂ θ η).continuous
  have : CompleteSpace Ksub := hKclosed.completeSpace_coe
  let N := Ksubᗮ
  let φ : N →L[ℝ] ℝ :=
    (innerSL ℝ (centeredLp hz)).comp ((responseMix M₁ M₂ θ η).comp N.subtypeL)
  let rhsN : N := (InnerProductSpace.toDual ℝ N).symm φ
  let xN : N := hcoerc.continuousLinearEquivOfBilin.symm rhsN
  have htestN : ∀ w : N,
      responseBilin M₁ M₂ θ η xN.1 w.1 = ⟪centeredLp hz, responseMix M₁ M₂ θ η w.1⟫_ℝ := by
    intro w
    have h1 := hcoerc.continuousLinearEquivOfBilin_apply xN w
    simp only [xN, ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 : ⟪rhsN, w⟫_ℝ = φ w := by
      dsimp [rhsN]
      exact InnerProductSpace.toDual_symm_apply (x := w) (y := φ)
    rw [ContinuousLinearMap.bilinearComp_apply] at h1
    exact h1.symm.trans h2
  -- Extend from N = Kᗮ to the full centered marginal space E = K ⊕ Kᗮ
  have htestAll : ∀ v : WithLp 2 (↥M₁ × ↥M₂),
      responseBilin M₁ M₂ θ η xN.1 v = ⟪centeredLp hz, responseMix M₁ M₂ θ η v⟫_ℝ := by
    intro v
    let vK : WithLp 2 (↥M₁ × ↥M₂) := Ksub.starProjection v
    have hvK_mem : vK ∈ Ksub := Submodule.starProjection_apply_mem Ksub v
    let vN : N := ⟨v - vK, Ksub.sub_starProjection_mem_orthogonal v⟩
    have hv : v = vK + vN.1 := by simp [vN]
    rw [hv, map_add, map_add, inner_add_right]
    have hzeroL : responseBilin M₁ M₂ θ η xN.1 vK = 0 := by
      rw [responseBilin_symm, ← responseOp_inner]
      have h0 : responseOp M₁ M₂ θ η vK = 0 := hvK_mem
      rw [h0, inner_zero_left]
    have hzeroR : ⟪centeredLp hz, responseMix M₁ M₂ θ η vK⟫_ℝ = 0 := hsolv vK hvK_mem
    rw [hzeroL, hzeroR, zero_add, zero_add]
    exact htestN vN
  let H_lp : Lp ℝ 2 μ := (xN.1.ofLp.1 : Lp ℝ 2 μ)
  let K_lp : Lp ℝ 2 μ := (xN.1.ofLp.2 : Lp ℝ 2 μ)
  have hcorrZH : HlsLean.Stability.corr μ (HlsLean.Stability.centered μ Z) H_lp =
      ⟪centeredLp hz, H_lp⟫_ℝ := by
    rw [inner_Lp_eq_corr]
    unfold HlsLean.Stability.corr
    refine integral_congr_ae ?_
    filter_upwards [centeredLp_coeFn hz] with x hx
    rw [hx]
  have hcorrZK : HlsLean.Stability.corr μ (HlsLean.Stability.centered μ Z) K_lp =
      ⟪centeredLp hz, K_lp⟫_ℝ := by
    rw [inner_Lp_eq_corr]
    unfold HlsLean.Stability.corr
    refine integral_congr_ae ?_
    filter_upwards [centeredLp_coeFn hz] with x hx
    rw [hx]
  have htestH : HlsLean.Stability.corr μ (HlsLean.Stability.centered μ Z) H_lp =
      (1 - θ) * HlsLean.Stability.corr μ H_lp H_lp - η * HlsLean.Stability.corr μ H_lp K_lp := by
    have h := htestAll (WithLp.toLp 2 (xN.1.ofLp.1, 0))
    rw [responseBilin_apply, responseMix_apply] at h
    simp only [ZeroMemClass.coe_zero, inner_zero_right, add_zero, zero_add, mul_zero, smul_zero,
      inner_smul_right] at h
    rw [hcorrZH, ← inner_Lp_eq_corr, ← inner_Lp_eq_corr]
    have hcomm : ⟪K_lp, H_lp⟫_ℝ = ⟪H_lp, K_lp⟫_ℝ := real_inner_comm H_lp K_lp
    change θ * (1 - θ) * ⟪H_lp, H_lp⟫_ℝ - θ * η * ⟪K_lp, H_lp⟫_ℝ = θ * ⟪centeredLp hz, H_lp⟫_ℝ at h
    rw [hcomm] at h
    apply mul_left_cancel₀ hθ.1.ne'
    linarith
  have htestK : HlsLean.Stability.corr μ (HlsLean.Stability.centered μ Z) K_lp =
      (1 - η) * HlsLean.Stability.corr μ K_lp K_lp - θ * HlsLean.Stability.corr μ H_lp K_lp := by
    have h := htestAll (WithLp.toLp 2 (0, xN.1.ofLp.2))
    rw [responseBilin_apply, responseMix_apply] at h
    simp only [ZeroMemClass.coe_zero, inner_zero_right, add_zero, zero_add, mul_zero, smul_zero,
      inner_smul_right] at h
    rw [hcorrZK, ← inner_Lp_eq_corr, ← inner_Lp_eq_corr]
    change η * (1 - η) * ⟪K_lp, K_lp⟫_ℝ - θ * η * ⟪H_lp, K_lp⟫_ℝ = η * ⟪centeredLp hz, K_lp⟫_ℝ at h
    apply mul_left_cancel₀ hη.1.ne'
    linarith
  have hresp : HlsLean.Stability.Response μ Z H_lp K_lp θ η := by
    refine ⟨hθ, hη, hz, Lp.memLp H_lp, Lp.memLp K_lp, htestH, htestK, ?_⟩
    rw [← inner_Lp_eq_corr, ← norm_sq_Lp_eq_corr, ← norm_sq_Lp_eq_corr]
    exact hspec xN.1.ofLp.1 xN.1.ofLp.2
  refine ⟨H_lp, K_lp, xN, rfl, rfl, hresp, htestAll, ?_⟩
  rw [HlsLean.Stability.hessian_identity hresp, responseBilin_self,
    norm_sq_Lp_eq_corr, norm_sq_Lp_eq_corr, inner_Lp_eq_corr]
  ring

end LinearResponse

/-! ### Tao's 4-Positive-Squares Conformal-Diagonal Hessian (`tao_clarity_2` §8) -/

section ConformalFourSquares

/-- Spherical harmonic multiplicity `D_l` on `S^n`. -/
def zonalDim (n l : ℕ) : ℝ :=
  if l = 0 then 1
  else if l = 1 then (n : ℝ) + 1
  else (Nat.choose (n + l) l : ℝ) - (Nat.choose (n + l - 2) (l - 2) : ℝ)

/-- Conformal chordal kernel eigenvalue `k_l = ((n-α)/2)_l / ((n+α)/2)_l`. -/
def conformalEig (n : ℕ) (α : ℝ) (l : ℕ) : ℝ :=
  (ascPochhammer ℝ l).eval (((n : ℝ) - α) / 2) /
    (ascPochhammer ℝ l).eval (((n : ℝ) + α) / 2)

/-- Squared log-moment coefficient `a_l = D_l * ((l-1)! / (n)_l)^2`. -/
def logMomentSq (n l : ℕ) : ℝ :=
  zonalDim n l * ((Nat.factorial (l - 1) : ℝ) / (ascPochhammer ℝ l).eval (n : ℝ)) ^ 2

/-- Conformal diagonal exponent `θ₀ = (n + α) / (2 n)`. -/
def conformalTheta (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) + α) / (2 * (n : ℝ))

/-- Symmetric resolvent factor `R_l^+ = (1 + k_l) / (1 - θ₀ (1 + k_l))` (used for even `l ≥ 2`). -/
def resolventPlus (n : ℕ) (α : ℝ) (l : ℕ) : ℝ :=
  (1 + conformalEig n α l) / (1 - conformalTheta n α * (1 + conformalEig n α l))

/-- Antisymmetric resolvent factor `R_l^- = (1 - k_l) / (1 - θ₀ (1 - k_l))` (used for `l ≥ 1`). -/
def resolventMinus (n : ℕ) (α : ℝ) (l : ℕ) : ℝ :=
  (1 - conformalEig n α l) / (1 - conformalTheta n α * (1 - conformalEig n α l))

theorem ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (l : ℕ) :
    0 < (ascPochhammer ℝ l).eval x := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

theorem conformalEig_zero (n : ℕ) (α : ℝ) : conformalEig n α 0 = 1 := by
  simp [conformalEig]

theorem conformalEig_one {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    conformalEig n α 1 = (1 - conformalTheta n α) / conformalTheta n α := by
  unfold conformalEig conformalTheta
  simp only [ascPochhammer_one, Polynomial.eval_X]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hna : (n : ℝ) + α ≠ 0 := by positivity
  field_simp
  ring

theorem conformalEig_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) (l : ℕ) :
    0 < conformalEig n α l := by
  unfold conformalEig
  exact div_pos (ascPochhammer_eval_pos (by linarith) l)
    (ascPochhammer_eval_pos (by linarith) l)

theorem conformalEig_succ_lt {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) (l : ℕ) :
    conformalEig n α (l + 1) < conformalEig n α l := by
  unfold conformalEig
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
  have hkpos : 0 < (ascPochhammer ℝ l).eval (((n : ℝ) - α) / 2) /
      (ascPochhammer ℝ l).eval (((n : ℝ) + α) / 2) :=
    div_pos (ascPochhammer_eval_pos (by linarith) l) (ascPochhammer_eval_pos (by linarith) l)
  have hrat : (((n : ℝ) - α) / 2 + l) / (((n : ℝ) + α) / 2 + l) < 1 := by
    rw [div_lt_one (by positivity : 0 < ((n : ℝ) + α) / 2 + l)]
    linarith
  nlinarith

theorem conformalEig_strictAnti {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    StrictAnti (conformalEig n α) :=
  strictAnti_nat_of_succ_lt (conformalEig_succ_lt hα hαn)

theorem conformalEig_lt_one {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) {l : ℕ} (hl : 1 ≤ l) :
    conformalEig n α l < 1 := by
  rw [← conformalEig_zero n α]
  exact conformalEig_strictAnti hα hαn hl

theorem conformalTheta_mem_Ioo {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    conformalTheta n α ∈ Ioo (0 : ℝ) 1 := by
  unfold conformalTheta
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem resolventPlus_denom_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n)
    {l : ℕ} (hl : 2 ≤ l) :
    0 < 1 - conformalTheta n α * (1 + conformalEig n α l) := by
  have hθ := conformalTheta_mem_Ioo hn hα hαn
  have hk1 : conformalEig n α l < conformalEig n α 1 :=
    conformalEig_strictAnti hα hαn (by omega)
  rw [conformalEig_one hn hα] at hk1
  have hmul : conformalTheta n α * conformalEig n α l < 1 - conformalTheta n α := by
    rwa [lt_div_iff₀' hθ.1] at hk1
  linarith

theorem resolventPlus_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n)
    {l : ℕ} (hl : 2 ≤ l) :
    0 < resolventPlus n α l :=
  div_pos (by linarith [conformalEig_pos hα hαn l]) (resolventPlus_denom_pos hn hα hαn hl)

theorem resolventMinus_denom_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) (l : ℕ) :
    0 < 1 - conformalTheta n α * (1 - conformalEig n α l) := by
  have hθ := conformalTheta_mem_Ioo hn hα hαn
  have hk : 0 < conformalEig n α l := conformalEig_pos hα hαn l
  nlinarith [hθ.1, hθ.2, hk]

theorem resolventMinus_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n)
    {l : ℕ} (hl : 1 ≤ l) :
    0 < resolventMinus n α l :=
  div_pos (sub_pos.mpr (conformalEig_lt_one hα hαn hl)) (resolventMinus_denom_pos hn hα hαn l)

theorem zonalDim_pos {n l : ℕ} (hn : 0 < n) : 0 < zonalDim n l := by
  unfold zonalDim
  split_ifs with h0 h1
  · norm_num
  · positivity
  · have hl2 : 2 ≤ l := by omega
    set m : ℕ := n + l - 2
    set k : ℕ := l - 2
    have hnl : n + l = m + 2 := by omega
    have hl : l = k + 2 := by omega
    have hkm : k + 1 ≤ m := by omega
    have hlt : Nat.choose m k < Nat.choose (m + 2) (k + 2) := by
      have h1 : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      have h2 : Nat.choose (m + 2) (k + 2) = Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      have hp : 0 < Nat.choose m (k + 1) := Nat.choose_pos hkm
      omega
    have hcast : (Nat.choose m k : ℝ) < (Nat.choose (m + 2) (k + 2) : ℝ) := by
      exact_mod_cast hlt
    rw [hnl, hl]
    linarith

theorem logMomentSq_pos {n l : ℕ} (hn : 0 < n) : 0 < logMomentSq n l := by
  unfold logMomentSq
  have h1 : 0 < zonalDim n l := zonalDim_pos hn
  have h2 : 0 < (Nat.factorial (l - 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : 0 < (ascPochhammer ℝ l).eval (n : ℝ) :=
    ascPochhammer_eval_pos (Nat.cast_pos.mpr hn) l
  positivity

private theorem ascPochhammer_nat_eq_choose_mul_fac {n l : ℕ} (hn : 0 < n) :
    (ascPochhammer ℝ l).eval (n : ℝ) = (Nat.choose (n + l - 1) l : ℝ) * (Nat.factorial l : ℝ) := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih]
    have h1 : (Nat.choose (n + (k + 1) - 1) (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) =
        (Nat.choose (n + k - 1) k : ℝ) * (Nat.factorial k : ℝ) * ((n : ℝ) + k) := by
      have hnat : Nat.choose (n + k) (k + 1) * Nat.factorial (k + 1) =
          Nat.choose (n + k - 1) k * Nat.factorial k * (n + k) := by
        have hstep : (k + 1) * Nat.choose (n + k) (k + 1) = (n + k) * Nat.choose (n + k - 1) k := by
          have := Nat.add_one_mul_choose_eq (n + k - 1) k
          rw [show n + k - 1 + 1 = n + k by omega] at this
          linarith
        calc Nat.choose (n + k) (k + 1) * Nat.factorial (k + 1)
            = ((k + 1) * Nat.choose (n + k) (k + 1)) * Nat.factorial k := by
              rw [Nat.factorial_succ]; ring
          _ = ((n + k) * Nat.choose (n + k - 1) k) * Nat.factorial k := by rw [hstep]
          _ = Nat.choose (n + k - 1) k * Nat.factorial k * (n + k) := by ring
      have hcast : (Nat.choose (n + k) (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) =
          (Nat.choose (n + k - 1) k : ℝ) * (Nat.factorial k : ℝ) * ((n : ℝ) + k) := by
        exact_mod_cast hnat
      simpa only [show n + (k + 1) - 1 = n + k by omega] using hcast
    exact h1.symm

theorem logMomentSq_le_two_div_sq {n l : ℕ} (hn : 0 < n) (hl : 1 ≤ l) :
    logMomentSq n l ≤ 2 / (l : ℝ) ^ 2 := by
  unfold logMomentSq
  rw [ascPochhammer_nat_eq_choose_mul_fac hn]
  have hfac : (Nat.factorial l : ℝ) = (l : ℝ) * (Nat.factorial (l - 1) : ℝ) := by
    cases l with
    | zero => omega
    | succ m =>
      simp only [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac_ne : (Nat.factorial (l - 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hch_pos : (1 : ℝ) ≤ (Nat.choose (n + l - 1) l : ℝ) := by
    have : 1 ≤ Nat.choose (n + l - 1) l := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hratio : (Nat.factorial (l - 1) : ℝ) /
      ((Nat.choose (n + l - 1) l : ℝ) * (Nat.factorial l : ℝ)) =
      1 / ((l : ℝ) * (Nat.choose (n + l - 1) l : ℝ)) := by
    rw [hfac]; field_simp
  rw [hratio]
  have hdim_le : zonalDim n l ≤ 2 * (Nat.choose (n + l - 1) l : ℝ) := by
    unfold zonalDim
    split_ifs with h0 h1
    · omega
    · subst h1
      simp only [Nat.add_sub_cancel, Nat.choose_one_right]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · set m : ℕ := n + l - 2
      set k : ℕ := l - 2
      have hnl : n + l = m + 2 := by omega
      have hnl1 : n + l - 1 = m + 1 := by omega
      have hlk : l = k + 2 := by omega
      have hkm : k + 2 ≤ m + 1 := by omega
      have hnat_le : Nat.choose (m + 2) (k + 2) ≤ 2 * Nat.choose (m + 1) (k + 2) + Nat.choose m k := by
        have hp1 : Nat.choose (m + 2) (k + 2) = Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) :=
          Nat.choose_succ_succ (m + 1) (k + 1)
        have hp2 : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
          Nat.choose_succ_succ m k
        have hrec := Nat.add_one_mul_choose_eq m (k + 1)
        have hmul : (k + 2) * Nat.choose m (k + 1) ≤ (k + 2) * Nat.choose (m + 1) (k + 2) := by
          calc (k + 2) * Nat.choose m (k + 1)
              ≤ (m + 1) * Nat.choose m (k + 1) := Nat.mul_le_mul_right _ hkm
            _ = Nat.choose (m + 1) (k + 2) * (k + 2) := hrec
            _ = (k + 2) * Nat.choose (m + 1) (k + 2) := mul_comm _ _
        have hle_mid : Nat.choose m (k + 1) ≤ Nat.choose (m + 1) (k + 2) :=
          Nat.le_of_mul_le_mul_left hmul (by omega)
        omega
      have hcast : (Nat.choose (m + 2) (k + 2) : ℝ) ≤
          2 * (Nat.choose (m + 1) (k + 2) : ℝ) + (Nat.choose m k : ℝ) := by
        exact_mod_cast hnat_le
      rw [hnl1, hnl, hlk]
      linarith
  have h1 : zonalDim n l * (1 / ((l : ℝ) * (Nat.choose (n + l - 1) l : ℝ))) ^ 2 ≤
      2 * (Nat.choose (n + l - 1) l : ℝ) * (1 / ((l : ℝ) * (Nat.choose (n + l - 1) l : ℝ))) ^ 2 := by
    gcongr
  refine h1.trans ?_
  have hch_pos' : 0 < (Nat.choose (n + l - 1) l : ℝ) := by linarith
  have hsimp : 2 * (Nat.choose (n + l - 1) l : ℝ) *
      (1 / ((l : ℝ) * (Nat.choose (n + l - 1) l : ℝ))) ^ 2 =
      (2 / (l : ℝ) ^ 2) / (Nat.choose (n + l - 1) l : ℝ) := by
    field_simp
  rw [hsimp]
  exact div_le_self (by positivity) hch_pos

/-- Linear equivalence mapping affine parameter velocities `(dθ, dη, dβ, dγ)` to Tao's
four conformal-diagonal coordinates `(dα, b, d, c)`. -/
def velocityEquiv (n : ℕ) (hn : 0 < n) : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) where
  toFun v :=
    let (dθ, dη, dβ, dγ) := v
    ((n : ℝ) * (dθ + dη) + dβ + dγ,
     dβ + dγ,
     (n : ℝ) * (dθ - dη),
     (n : ℝ) * (dθ - dη) + dβ - dγ)
  invFun w :=
    let (dα, b, d, c) := w
    ((dα - b + d) / (2 * (n : ℝ)),
     (dα - b - d) / (2 * (n : ℝ)),
     (b + c - d) / 2,
     (b - c + d) / 2)
  map_add' := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩
    ext <;> dsimp <;> ring
  map_smul' := by
    rintro s ⟨a, b, c, d⟩
    ext <;> dsimp <;> ring
  left_inv := by
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rintro ⟨dθ, dη, dβ, dγ⟩
    ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rintro ⟨dα, b, d, c⟩
    ext <;> dsimp <;> field_simp <;> ring

/-- **Mode-by-Mode Schur-Complement & Exchange-Parity Identity (`tao_clarity_2` §8):**
In harmonic degree `l ≥ 1` at the conformal diagonal (`θ = η = θ₀`), solving the 2×2
marginal response system `(1 - θ₀) H - θ₀ k_l K = u + k_l v`,
`(1 - θ₀) K - θ₀ k_l H = k_l u + v` decomposes the mode-`l` Hessian contribution
`u(u + k_l v) + v(k_l u + v) + θ₀((u + k_l v) H + (k_l u + v) K)` into exact
symmetric (`+`) and antisymmetric (`-`) squares, with automatic cancellation of the
singular `l = 1` symmetric channel (`u + v = 0` for all odd `l`). -/
theorem conformal_mode_schur_identity {θ₀ k u v H K : ℝ}
    (hH : (1 - θ₀) * H - θ₀ * k * K = u + k * v)
    (hK : (1 - θ₀) * K - θ₀ * k * H = k * u + v)
    (hplus : u + v = 0 ∨ 1 - θ₀ * (1 + k) ≠ 0)
    (hminus : 1 - θ₀ * (1 - k) ≠ 0) :
    u * (u + k * v) + v * (k * u + v) + θ₀ * ((u + k * v) * H + (k * u + v) * K) =
      (if u + v = 0 then 0 else ((u + v) ^ 2 / 2) * ((1 + k) / (1 - θ₀ * (1 + k)))) +
      ((u - v) ^ 2 / 2) * ((1 - k) / (1 - θ₀ * (1 - k))) := by
  have hsum_eq : (1 - θ₀ * (1 + k)) * (H + K) = (1 + k) * (u + v) := by
    linear_combination hH + hK
  have hdiff_eq : (1 - θ₀ * (1 - k)) * (H - K) = (1 - k) * (u - v) := by
    linear_combination hH - hK
  have hdiff_val : H - K = (1 - k) * (u - v) / (1 - θ₀ * (1 - k)) :=
    (eq_div_iff hminus).mpr (by linarith)
  have hquad_split :
      u * (u + k * v) + v * (k * u + v) + θ₀ * ((u + k * v) * H + (k * u + v) * K) =
        ((1 + k) * (u + v) ^ 2 + θ₀ * (1 + k) * (u + v) * (H + K)) / 2 +
        ((1 - k) * (u - v) ^ 2 + θ₀ * (1 - k) * (u - v) * (H - K)) / 2 := by
    ring
  rw [hquad_split, hdiff_val]
  have hminus_term :
      ((1 - k) * (u - v) ^ 2 + θ₀ * (1 - k) * (u - v) * ((1 - k) * (u - v) / (1 - θ₀ * (1 - k)))) / 2 =
        ((u - v) ^ 2 / 2) * ((1 - k) / (1 - θ₀ * (1 - k))) := by
    apply mul_right_cancel₀ hminus
    have hmul : ((1 - k) * (u - v) / (1 - θ₀ * (1 - k))) * (1 - θ₀ * (1 - k)) = (1 - k) * (u - v) :=
      div_mul_cancel₀ _ hminus
    have hmul2 : ((1 - k) / (1 - θ₀ * (1 - k))) * (1 - θ₀ * (1 - k)) = 1 - k :=
      div_mul_cancel₀ _ hminus
    linear_combination
      (θ₀ * (1 - k) * (u - v) / 2) * hmul - ((u - v) ^ 2 / 2) * hmul2
  rw [hminus_term]
  congr 1
  split_ifs with huv
  · rw [huv]; ring
  · have hp : 1 - θ₀ * (1 + k) ≠ 0 := hplus.resolve_left huv
    have hsum_val : H + K = (1 + k) * (u + v) / (1 - θ₀ * (1 + k)) :=
      (eq_div_iff hp).mpr (by linarith)
    rw [hsum_val]
    apply mul_right_cancel₀ hp
    have hmul : ((1 + k) * (u + v) / (1 - θ₀ * (1 + k))) * (1 - θ₀ * (1 + k)) = (1 + k) * (u + v) :=
      div_mul_cancel₀ _ hp
    have hmul2 : ((1 + k) / (1 - θ₀ * (1 + k))) * (1 - θ₀ * (1 + k)) = 1 + k :=
      div_mul_cancel₀ _ hp
    linear_combination
      (θ₀ * (1 + k) * (u + v) / 2) * hmul - ((u + v) ^ 2 / 2) * hmul2

/-- The Beta(`a, b`) probability measure on `ℝ` supported on `(0, 1)`. -/
def betaProbMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    ENNReal.ofReal ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
      Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)) x)

theorem isProbabilityMeasure_betaProbMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaProbMeasure a b) := by
  constructor
  unfold betaProbMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hB : 0 < Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (add_pos ha hb))
  have hint_ii : IntervalIntegrable (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)) volume 0 1 :=
    Scout4.Beta.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
  have hint_Ioo : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) volume := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint_ii
    exact hint_ii
  have hint : Integrable
      (fun x => (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
        Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)) x) volume :=
    (hint_Ioo.integrable_indicator measurableSet_Ioo).const_mul _
  have hnn : 0 ≤ᵐ[volume] fun x => (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
      Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)) x := by
    refine Filter.Eventually.of_forall fun x => mul_nonneg (inv_nonneg.mpr hB.le) ?_
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
    · rw [Set.indicator_of_notMem hx]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    Scout4.Beta.integral_rpow_mul_one_sub_rpow ha hb, inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one]

/-- First-principles positivity of the chordal log-variance `Var_{Beta(a, b)}(log t) > 0`. -/
theorem betaChordLogVariance_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < HlsLean.Stability.variance (betaProbMeasure a b) Real.log := by
  have : IsProbabilityMeasure (betaProbMeasure a b) := isProbabilityMeasure_betaProbMeasure ha hb
  have hB : 0 < Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
      (Real.Gamma_pos_of_pos (add_pos ha hb))
  -- 1. Prove MemLp Real.log 2 (betaProbMeasure a b) via |log x|^2 ≤ (4/a)^2 * x^(-a/2) on (0, 1)
  have hlog_mem : MemLp Real.log 2 (betaProbMeasure a b) := by
    rw [memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable]
    refine ⟨(Real.measurable_log.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (Real.log x))]
    unfold betaProbMeasure
    have hdens_meas : Measurable fun x : ℝ =>
        ENNReal.ofReal ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
          Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)) x) :=
      (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).indicator
        measurableSet_Ioo |>.const_mul _ |>.ennreal_ofReal)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas (Real.measurable_log.pow_const 2).ennreal_ofReal]
    have hdom_ii : IntervalIntegrable (fun x : ℝ => x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)) volume 0 1 :=
      Scout4.Beta.intervalIntegrable_rpow_mul_one_sub_rpow (half_pos ha) hb
    have hdom_Ioo : IntegrableOn (fun x : ℝ => x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) volume := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hdom_ii
    have hdom : Integrable
        (fun x : ℝ => ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ * (4 / a) ^ 2) *
          Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a / 2 - 1) * (1 - t) ^ (b - 1)) x) volume :=
      (hdom_Ioo.integrable_indicator measurableSet_Ioo).const_mul _
    have hdom_lt : ∫⁻ x : ℝ, ENNReal.ofReal
        (((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ * (4 / a) ^ 2) *
          Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a / 2 - 1) * (1 - t) ^ (b - 1)) x) < ⊤ := by
      rw [← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by
        refine mul_nonneg (by positivity) ?_
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
        · rw [Set.indicator_of_notMem hx])]
      exact hdom.2
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hdom_lt
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hw_nn : 0 ≤ (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
          (x ^ (a - 1) * (1 - x) ^ (b - 1)) :=
        mul_nonneg (inv_nonneg.mpr hB.le)
          (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
      rw [← ENNReal.ofReal_mul hw_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlog_bd : |Real.log x| ≤ (4 / a) * x ^ (-a / 4) := by
        rw [abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le), ← Real.log_inv]
        have h1 : Real.log (x⁻¹ ^ (a / 4)) ≤ x⁻¹ ^ (a / 4) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hx.1) (a / 4))]
        rw [Real.log_rpow (inv_pos.mpr hx.1)] at h1
        have h2 : Real.log x⁻¹ ≤ (4 / a) * x⁻¹ ^ (a / 4) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / a)
          have hcancel : (4 / a) * (a / 4 * Real.log x⁻¹) = Real.log x⁻¹ := by field_simp
          rwa [hcancel] at this
        refine h2.trans_eq ?_
        rw [Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le, neg_div]
      have hlog_sq : Real.log x ^ 2 ≤ (4 / a) ^ 2 * x ^ (-a / 2) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2
        rw [sq_abs, mul_pow, ← Real.rpow_natCast (x ^ (-a / 4)) 2, ← Real.rpow_mul hx.1.le] at hsq
        have hexp : -a / 4 * (2 : ℕ) = -a / 2 := by push_cast; ring
        rwa [hexp] at hsq
      have hpow : x ^ (a - 1) * x ^ (-a / 2) = x ^ (a / 2 - 1) := by
        rw [← Real.rpow_add hx.1]
        congr 1; ring
      calc (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
              (x ^ (a - 1) * (1 - x) ^ (b - 1)) * Real.log x ^ 2
          ≤ (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
              (x ^ (a - 1) * (1 - x) ^ (b - 1)) * ((4 / a) ^ 2 * x ^ (-a / 2)) :=
            mul_le_mul_of_nonneg_left hlog_sq hw_nn
        _ = (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ * (4 / a) ^ 2 *
              ((x ^ (a - 1) * x ^ (-a / 2)) * (1 - x) ^ (b - 1)) := by ring
        _ = (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ * (4 / a) ^ 2 *
              (x ^ (a / 2 - 1) * (1 - x) ^ (b - 1)) := by rw [hpow]
    · simp [Set.indicator_of_notMem hx]
  -- 2. Prove Nonconstant (betaProbMeasure a b) Real.log
  have hnonconst : HlsLean.Stability.Nonconstant (betaProbMeasure a b) Real.log := by
    intro c hc
    have hpos_meas : ∀ s : Set ℝ, MeasurableSet s → s ⊆ Ioo 0 1 → 0 < volume s →
        0 < betaProbMeasure a b s := by
      intro s hs hsub hvol
      unfold betaProbMeasure
      rw [withDensity_apply _ hs]
      refine (lintegral_pos_iff_support ?_).mpr ?_
      · exact (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).indicator
          measurableSet_Ioo |>.const_mul _ |>.ennreal_ofReal)
      · have hsup : s ⊆ Function.support (fun x =>
            ENNReal.ofReal ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))⁻¹ *
              Set.indicator (Ioo (0 : ℝ) 1) (fun t => t ^ (a - 1) * (1 - t) ^ (b - 1)) x)) := by
          intro x hx
          have hxo := hsub hx
          simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le,
            Set.indicator_of_mem hxo]
          exact mul_pos (inv_pos.mpr hB)
            (mul_pos (Real.rpow_pos_of_pos hxo.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hxo.2) _))
        rw [Measure.restrict_apply' hs, Set.inter_eq_right.mpr hsup]
        exact hvol
    have h1_pos : 0 < betaProbMeasure a b (Ioo (1 / 4 : ℝ) (1 / 2)) :=
      hpos_meas _ measurableSet_Ioo (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by rw [Real.volume_Ioo]; norm_num)
    have h2_pos : 0 < betaProbMeasure a b (Ioo (1 / 2 : ℝ) (3 / 4)) :=
      hpos_meas _ measurableSet_Ioo (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (by rw [Real.volume_Ioo]; norm_num)
    have hex1 : ∃ x ∈ Ioo (1 / 4 : ℝ) (1 / 2), Real.log x = c := by
      have hne : (ae ((betaProbMeasure a b).restrict (Ioo (1 / 4 : ℝ) (1 / 2)))).NeBot :=
        ae_neBot.mpr (mt Measure.restrict_eq_zero.mp h1_pos.ne')
      exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hc)).exists
    have hex2 : ∃ y ∈ Ioo (1 / 2 : ℝ) (3 / 4), Real.log y = c := by
      have hne : (ae ((betaProbMeasure a b).restrict (Ioo (1 / 2 : ℝ) (3 / 4)))).NeBot :=
        ae_neBot.mpr (mt Measure.restrict_eq_zero.mp h2_pos.ne')
      exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae hc)).exists
    obtain ⟨x, hx, hxc⟩ := hex1
    obtain ⟨y, hy, hyc⟩ := hex2
    have hlt : Real.log x < Real.log y :=
      Real.log_lt_log (by linarith [hx.1]) (by linarith [hx.2, hy.1])
    linarith
  exact HlsLean.Stability.variance_pos hlog_mem hnonconst

/-- The three convergent conformal harmonic series coefficients in Tao's 4-square Hessian. -/
def conformalEvenPlusCoeff (n : ℕ) (α : ℝ) : ℝ :=
  ∑' l : ℕ, if 2 ≤ l ∧ Even l then logMomentSq n l * resolventPlus n α l else 0

def conformalEvenMinusCoeff (n : ℕ) (α : ℝ) : ℝ :=
  ∑' l : ℕ, if 2 ≤ l ∧ Even l then logMomentSq n l * resolventMinus n α l else 0

def conformalOddMinusCoeff (n : ℕ) (α : ℝ) : ℝ :=
  ∑' l : ℕ, if 1 ≤ l ∧ Odd l then logMomentSq n l * resolventMinus n α l else 0

theorem summable_conformalEvenPlus {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    Summable (fun l : ℕ => if 2 ≤ l ∧ Even l then logMomentSq n l * resolventPlus n α l else 0) := by
  let M : ℝ := 2 / (1 - conformalTheta n α * (1 + conformalEig n α 2))
  have hden2 : 0 < 1 - conformalTheta n α * (1 + conformalEig n α 2) :=
    resolventPlus_denom_pos hn hα hαn le_rfl
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * M))
  · split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventPlus_pos hn hα hαn h.1).le
    · exact le_rfl
  · split_ifs with h
    · have hθ := conformalTheta_mem_Ioo hn hα hαn
      have hk_le : conformalEig n α l ≤ conformalEig n α 2 :=
        (conformalEig_strictAnti hα hαn).antitone h.1
      have hk_lt1 : conformalEig n α l < 1 := conformalEig_lt_one hα hαn (by omega)
      have hR_le : resolventPlus n α l ≤ M := by
        unfold resolventPlus
        have hden_ge : 1 - conformalTheta n α * (1 + conformalEig n α 2) ≤
            1 - conformalTheta n α * (1 + conformalEig n α l) := by
          nlinarith [hθ.1]
        calc (1 + conformalEig n α l) / (1 - conformalTheta n α * (1 + conformalEig n α l))
            ≤ 2 / (1 - conformalTheta n α * (1 + conformalEig n α l)) :=
              div_le_div_of_nonneg_right (by linarith) (resolventPlus_denom_pos hn hα hαn h.1).le
          _ ≤ 2 / (1 - conformalTheta n α * (1 + conformalEig n α 2)) :=
              div_le_div_of_nonneg_left (by norm_num) hden2 hden_ge
      calc logMomentSq n l * resolventPlus n α l
          ≤ (2 / (l : ℝ) ^ 2) * M :=
            mul_le_mul (logMomentSq_le_two_div_sq hn (by omega)) hR_le
              (resolventPlus_pos hn hα hαn h.1).le (by positivity)
        _ = 2 * M * (1 / (l : ℝ) ^ 2) := by ring
    · positivity

theorem summable_conformalEvenMinus {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    Summable (fun l : ℕ => if 2 ≤ l ∧ Even l then logMomentSq n l * resolventMinus n α l else 0) := by
  have hθ := conformalTheta_mem_Ioo hn hα hαn
  let M : ℝ := 1 / (1 - conformalTheta n α)
  have hden : 0 < 1 - conformalTheta n α := sub_pos.mpr hθ.2
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * M))
  · split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventMinus_pos hn hα hαn (by omega)).le
    · exact le_rfl
  · split_ifs with h
    · have hk := conformalEig_pos hα hαn l
      have hR_le : resolventMinus n α l ≤ M := by
        unfold resolventMinus
        have hden_ge : 1 - conformalTheta n α ≤ 1 - conformalTheta n α * (1 - conformalEig n α l) := by
          nlinarith [hθ.1]
        calc (1 - conformalEig n α l) / (1 - conformalTheta n α * (1 - conformalEig n α l))
            ≤ 1 / (1 - conformalTheta n α * (1 - conformalEig n α l)) :=
              div_le_div_of_nonneg_right (by linarith) (resolventMinus_denom_pos hn hα hαn l).le
          _ ≤ 1 / (1 - conformalTheta n α) :=
              div_le_div_of_nonneg_left zero_le_one hden hden_ge
      calc logMomentSq n l * resolventMinus n α l
          ≤ (2 / (l : ℝ) ^ 2) * M :=
            mul_le_mul (logMomentSq_le_two_div_sq hn (by omega)) hR_le
              (resolventMinus_pos hn hα hαn (by omega)).le (by positivity)
        _ = 2 * M * (1 / (l : ℝ) ^ 2) := by ring
    · positivity

theorem summable_conformalOddMinus {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    Summable (fun l : ℕ => if 1 ≤ l ∧ Odd l then logMomentSq n l * resolventMinus n α l else 0) := by
  have hθ := conformalTheta_mem_Ioo hn hα hαn
  let M : ℝ := 1 / (1 - conformalTheta n α)
  have hden : 0 < 1 - conformalTheta n α := sub_pos.mpr hθ.2
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * M))
  · split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventMinus_pos hn hα hαn h.1).le
    · exact le_rfl
  · split_ifs with h
    · have hk := conformalEig_pos hα hαn l
      have hR_le : resolventMinus n α l ≤ M := by
        unfold resolventMinus
        have hden_ge : 1 - conformalTheta n α ≤ 1 - conformalTheta n α * (1 - conformalEig n α l) := by
          nlinarith [hθ.1]
        calc (1 - conformalEig n α l) / (1 - conformalTheta n α * (1 - conformalEig n α l))
            ≤ 1 / (1 - conformalTheta n α * (1 - conformalEig n α l)) :=
              div_le_div_of_nonneg_right (by linarith) (resolventMinus_denom_pos hn hα hαn l).le
          _ ≤ 1 / (1 - conformalTheta n α) :=
              div_le_div_of_nonneg_left zero_le_one hden hden_ge
      calc logMomentSq n l * resolventMinus n α l
          ≤ (2 / (l : ℝ) ^ 2) * M :=
            mul_le_mul (logMomentSq_le_two_div_sq hn h.1) hR_le
              (resolventMinus_pos hn hα hαn h.1).le (by positivity)
        _ = 2 * M * (1 / (l : ℝ) ^ 2) := by ring
    · positivity

theorem conformalEvenPlusCoeff_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    0 < conformalEvenPlusCoeff n α := by
  unfold conformalEvenPlusCoeff
  have h2 : 0 < (if 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) then logMomentSq n 2 * resolventPlus n α 2 else 0) := by
    simp only [le_refl, even_two, and_self, ↓reduceIte]
    exact mul_pos (logMomentSq_pos hn) (resolventPlus_pos hn hα hαn le_rfl)
  exact h2.trans_le ((summable_conformalEvenPlus hn hα hαn).le_tsum 2 fun l _ => by
    split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventPlus_pos hn hα hαn h.1).le
    · exact le_rfl)

theorem conformalEvenMinusCoeff_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    0 < conformalEvenMinusCoeff n α := by
  unfold conformalEvenMinusCoeff
  have h2 : 0 < (if 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) then logMomentSq n 2 * resolventMinus n α 2 else 0) := by
    simp only [le_refl, even_two, and_self, ↓reduceIte]
    exact mul_pos (logMomentSq_pos hn) (resolventMinus_pos hn hα hαn (by decide))
  exact h2.trans_le ((summable_conformalEvenMinus hn hα hαn).le_tsum 2 fun l _ => by
    split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventMinus_pos hn hα hαn (by omega)).le
    · exact le_rfl)

theorem conformalOddMinusCoeff_pos {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    0 < conformalOddMinusCoeff n α := by
  unfold conformalOddMinusCoeff
  have h1 : 0 < (if 1 ≤ (1 : ℕ) ∧ Odd (1 : ℕ) then logMomentSq n 1 * resolventMinus n α 1 else 0) := by
    simp only [le_refl, odd_one, and_self, ↓reduceIte]
    exact mul_pos (logMomentSq_pos hn) (resolventMinus_pos hn hα hαn le_rfl)
  exact h1.trans_le ((summable_conformalOddMinus hn hα hαn).le_tsum 1 fun l _ => by
    split_ifs with h
    · exact mul_nonneg (logMomentSq_pos hn).le (resolventMinus_pos hn hα hαn h.1).le
    · exact le_rfl)

/-- Tao's 4-Positive-Squares Conformal-Diagonal Hessian of `log C_#(θ, η, β, γ)`. -/
def conformalHessian (n : ℕ) (α : ℝ) (v : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (dθ, dη, dβ, dγ) := v
  let dα := (n : ℝ) * (dθ + dη) + dβ + dγ
  let b := dβ + dγ
  let d := (n : ℝ) * (dθ - dη)
  let c := d + dβ - dγ
  dα ^ 2 * ((1 / 4 : ℝ) * HlsLean.Stability.variance (betaProbMeasure (α / 2) ((n : ℝ) / 2)) Real.log) +
    (b ^ 2 / 2) * conformalEvenPlusCoeff n α +
    (d ^ 2 / 2) * conformalEvenMinusCoeff n α +
    (c ^ 2 / 2) * conformalOddMinusCoeff n α

/-- **Positive Definiteness of Tao's 4-Positive-Squares Conformal-Diagonal Hessian (`tao_clarity_2` §8):**
For every `n ≥ 1`, `0 < α < n`, and every nonzero affine velocity `(dθ, dη, dβ, dγ) ≠ 0`,
`conformalHessian n α (dθ, dη, dβ, dγ) > 0`, with zero residual hypotheses. -/
theorem conformal_hessian_four_squares_pos_def {n : ℕ} {α : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hαn : α < n) {v : ℝ × ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    0 < conformalHessian n α v := by
  rcases v with ⟨dθ, dη, dβ, dγ⟩
  have hw : velocityEquiv n hn (dθ, dη, dβ, dγ) ≠ 0 := by
    intro h0
    apply hv
    have := (velocityEquiv n hn).injective (h0.trans (map_zero _).symm)
    exact this
  unfold conformalHessian
  dsimp only
  have hc1 : 0 < (1 / 4 : ℝ) *
      HlsLean.Stability.variance (betaProbMeasure (α / 2) ((n : ℝ) / 2)) Real.log :=
    mul_pos (by norm_num) (betaChordLogVariance_pos (half_pos hα) (half_pos (Nat.cast_pos.mpr hn)))
  have hc2 : 0 < conformalEvenPlusCoeff n α := conformalEvenPlusCoeff_pos hn hα hαn
  have hc3 : 0 < conformalEvenMinusCoeff n α := conformalEvenMinusCoeff_pos hn hα hαn
  have hc4 : 0 < conformalOddMinusCoeff n α := conformalOddMinusCoeff_pos hn hα hαn
  set dα := (n : ℝ) * (dθ + dη) + dβ + dγ
  set b := dβ + dγ
  set d := (n : ℝ) * (dθ - dη)
  set c := d + dβ - dγ
  have hnotall : dα ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    rcases h with ⟨h1, h2, h3, h4⟩
    ext <;> dsimp [velocityEquiv] <;> assumption
  have t1 : 0 ≤ dα ^ 2 * ((1 / 4 : ℝ) *
      HlsLean.Stability.variance (betaProbMeasure (α / 2) ((n : ℝ) / 2)) Real.log) := by positivity
  have t2 : 0 ≤ b ^ 2 / 2 * conformalEvenPlusCoeff n α := by positivity
  have t3 : 0 ≤ d ^ 2 / 2 * conformalEvenMinusCoeff n α := by positivity
  have t4 : 0 ≤ c ^ 2 / 2 * conformalOddMinusCoeff n α := by positivity
  rcases hnotall with h | h | h | h
  · have : 0 < dα ^ 2 * ((1 / 4 : ℝ) *
        HlsLean.Stability.variance (betaProbMeasure (α / 2) ((n : ℝ) / 2)) Real.log) :=
      mul_pos (sq_pos_of_ne_zero h) hc1
    linarith
  · have : 0 < b ^ 2 / 2 * conformalEvenPlusCoeff n α :=
      mul_pos (div_pos (sq_pos_of_ne_zero h) two_pos) hc2
    linarith
  · have : 0 < d ^ 2 / 2 * conformalEvenMinusCoeff n α :=
      mul_pos (div_pos (sq_pos_of_ne_zero h) two_pos) hc3
    linarith
  · have : 0 < c ^ 2 / 2 * conformalOddMinusCoeff n α :=
      mul_pos (div_pos (sq_pos_of_ne_zero h) two_pos) hc4
    linarith

/-- Specialization along the fixed-order unweighted tilt `(1, -1, 0, 0)` recovers the exact
diagonal curvature series `L''(θ₀) = 2 n² ∑_{l≥1} a_l R_l^-` (`eq:diag-curv`). -/
theorem conformal_hessian_tilt_eq {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) (hαn : α < n) :
    conformalHessian n α (1, -1, 0, 0) =
      2 * (n : ℝ) ^ 2 * ∑' l : ℕ, if 1 ≤ l then logMomentSq n l * resolventMinus n α l else 0 := by
  unfold conformalHessian conformalEvenMinusCoeff conformalOddMinusCoeff
  dsimp only
  have h1 : (n : ℝ) * (1 + -1) + 0 + 0 = 0 := by ring
  have h2 : (0 : ℝ) + 0 = 0 := by ring
  have h3 : (n : ℝ) * (1 - -1) = 2 * (n : ℝ) := by ring
  rw [h1, h2, h3]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, zero_div, zero_add, add_zero, sub_zero]
  have heven := summable_conformalEvenMinus hn hα hαn
  have hodd := summable_conformalOddMinus hn hα hαn
  rw [show (2 * (n : ℝ)) ^ 2 / 2 = 2 * (n : ℝ) ^ 2 by ring, ← mul_add, ← heven.tsum_add hodd]
  congr 1
  refine tsum_congr fun l => ?_
  by_cases hl : 1 ≤ l
  · rcases Nat.even_or_odd l with he | ho
    · have hl2 : 2 ≤ l := by
        obtain ⟨k, hk⟩ := he
        omega
      have hno : ¬ Odd l := Nat.not_odd_iff_even.mpr he
      simp [hl, hl2, he, hno]
    · have hne : ¬ Even l := Nat.not_even_iff_odd.mpr ho
      simp [hl, ho, hne]
  · simp [hl, show ¬ 2 ≤ l by omega]

end ConformalFourSquares

/-! ## Section 3: Tao's Single Relaxed Second Variation, Local Bianchi–Egnell & Phase Alignment -/

section RelaxedSecondVariation

/-- Pointwise complex Mazur scalar cost `b_q(u) = (‖u‖^q - 1)/q - (Re u - 1)`. -/
def mazurCostC (q : ℝ) (u : ℂ) : ℝ :=
  (‖u‖ ^ q - 1) / q - (u.re - 1)

/-- Normalized phase cosine `Re(u)/‖u‖` (defaulting to `1` at `0`). -/
def phaseCos (u : ℂ) : ℝ :=
  if u = 0 then 1 else u.re / ‖u‖

theorem phaseCos_mem_Icc (u : ℂ) : phaseCos u ∈ Icc (-1 : ℝ) 1 := by
  unfold phaseCos
  split_ifs with hu
  · norm_num
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have habs : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
    rw [mem_Icc, le_div_iff₀ hn, div_le_iff₀ hn]
    have := abs_le.mp habs
    constructor <;> linarith

theorem mazurCostC_eq_cost {q : ℝ} (hq : 0 < q) (u : ℂ) :
    mazurCostC q u = HlsLean.Stability.cost q (‖u‖ ^ (q / 2)) (phaseCos u) := by
  unfold mazurCostC HlsLean.Stability.cost phaseCos
  split_ifs with hu
  · simp [hu, Real.zero_rpow hq.ne', Real.zero_rpow (half_pos hq).ne',
      Real.zero_rpow (div_pos two_pos hq).ne']
    ring
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hsq : (‖u‖ ^ (q / 2)) ^ 2 = ‖u‖ ^ q := by
      rw [← Real.rpow_natCast (‖u‖ ^ (q / 2)) 2, ← Real.rpow_mul hn.le]
      congr 1; norm_num
    have hinv : (‖u‖ ^ (q / 2)) ^ (2 / q) = ‖u‖ := by
      rw [← Real.rpow_mul hn.le, show q / 2 * (2 / q) = 1 by field_simp, Real.rpow_one]
    rw [hsq, hinv, div_mul_cancel₀ _ hn.ne']
    ring

theorem norm_mazur_sub_one_sq_eq_displacement {q : ℝ} (hq : 0 < q) (u : ℂ) :
    ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 =
      HlsLean.Stability.displacement (‖u‖ ^ (q / 2)) (phaseCos u) := by
  unfold HlsLean.Stability.displacement phaseCos
  have hnorm_sub : ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 =
      ‖HlsLean.Stability.mazur q u‖ ^ 2 + 1 - 2 * (HlsLean.Stability.mazur q u).re := by
    have h := norm_sub_sq_real (HlsLean.Stability.mazur q u) (1 : ℂ)
    rw [norm_one, one_pow, Complex.inner] at h
    simp only [one_mul, Complex.conj_re] at h
    linarith
  rw [hnorm_sub, HlsLean.Stability.mazur, HlsLean.Stability.norm_radial (half_pos hq)]
  split_ifs with hu
  · simp [hu, HlsLean.Stability.radial, Real.zero_rpow (half_pos hq).ne']
  · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hre : (HlsLean.Stability.radial (q / 2) u).re = ‖u‖ ^ (q / 2) * (u.re / ‖u‖) := by
      unfold HlsLean.Stability.radial
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hpow : ‖u‖ ^ (q / 2 - 1) * ‖u‖ = ‖u‖ ^ (q / 2) := by
        rw [← Real.rpow_add_one hn.ne']
        congr 1; ring
      calc ‖u‖ ^ (q / 2 - 1) * u.re
          = (‖u‖ ^ (q / 2 - 1) * ‖u‖) * (u.re / ‖u‖) := by field_simp
        _ = ‖u‖ ^ (q / 2) * (u.re / ‖u‖) := by rw [hpow]
    rw [hre]
    ring

/-- The exact scalar concentration constant for signed / complex scalars:
`κ_signed(q) = inf_{s ≥ 0} (s^2/q + 1 - 1/q + s^(2/q)) / (1 + s)^2`. -/
def kappaSigned (q : ℝ) : ℝ :=
  sInf ((fun s : ℝ => HlsLean.Stability.cost q s (-1) / (1 + s) ^ 2) '' Ici 0)

theorem kappa_pos {q : ℝ} (hq : 1 < q) : 0 < HlsLean.Stability.kappa q :=
  div_pos (lt_min zero_lt_one (by linarith)) (by linarith)

theorem kappa_le_dq {q : ℝ} (hq : 1 < q) :
    HlsLean.Stability.kappa q ≤ HlsLean.Stability.dq q := by
  unfold HlsLean.Stability.kappa HlsLean.Stability.dq
  have hq0 : 0 < q := by linarith
  rcases le_total 2 q with h2 | h2
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ q - 1), div_le_div_iff₀ hq0 (sq_pos_of_pos hq0)]
    nlinarith
  · rw [min_eq_right (by linarith : q - 1 ≤ 1), div_le_div_iff₀ hq0 (sq_pos_of_pos hq0)]
    have hq1 : 0 < q - 1 := by linarith
    have hprod : 0 ≤ (q - 1) * q * (2 - q) := mul_nonneg (mul_nonneg hq1.le hq0.le) (by linarith)
    nlinarith

theorem kappa_le_half {q : ℝ} (hq : 1 < q) :
    HlsLean.Stability.kappa q ≤ 1 / 2 := by
  unfold HlsLean.Stability.kappa
  have hq0 : 0 < q := by linarith
  rw [div_le_div_iff₀ hq0 two_pos]
  rcases le_total 2 q with h2 | h2
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ q - 1)]; linarith
  · rw [min_eq_right (by linarith : q - 1 ≤ 1)]; linarith

theorem kappa_half_le_kappaSigned {q : ℝ} (hq : 1 < q) :
    HlsLean.Stability.kappa q / 2 ≤ kappaSigned q := by
  unfold kappaSigned
  refine le_csInf ⟨_, mem_image_of_mem _ (self_mem_Ici : (0 : ℝ) ∈ Ici 0)⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hpos : 0 < (1 + s) ^ 2 := sq_pos_of_pos (by linarith [mem_Ici.mp hs])
  rw [le_div_iff₀ hpos]
  have hpc := (HlsLean.Stability.phase_cost hq hs (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).1
  rwa [show HlsLean.Stability.displacement s (-1) = (1 + s) ^ 2 by
    unfold HlsLean.Stability.displacement; ring] at hpc

theorem kappaSigned_pos {q : ℝ} (hq : 1 < q) : 0 < kappaSigned q :=
  lt_of_lt_of_le (half_pos (kappa_pos hq)) (kappa_half_le_kappaSigned hq)

theorem kappaSigned_le_kappa {q : ℝ} (hq : 1 < q) :
    kappaSigned q ≤ HlsLean.Stability.kappa q := by
  have hq0 : 0 < q := by linarith
  have hbdd : BddBelow ((fun s : ℝ => HlsLean.Stability.cost q s (-1) / (1 + s) ^ 2) '' Ici 0) :=
    ⟨HlsLean.Stability.kappa q / 2, by
      rintro _ ⟨s, hs, rfl⟩
      have hpos : 0 < (1 + s) ^ 2 := sq_pos_of_pos (by linarith [mem_Ici.mp hs])
      rw [le_div_iff₀ hpos]
      have hpc := (HlsLean.Stability.phase_cost hq hs (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).1
      rwa [show HlsLean.Stability.displacement s (-1) = (1 + s) ^ 2 by
        unfold HlsLean.Stability.displacement; ring] at hpc⟩
  have hle_zero : kappaSigned q ≤ 1 - 1 / q := by
    have h0 : kappaSigned q ≤ HlsLean.Stability.cost q 0 (-1) / (1 + 0) ^ 2 :=
      csInf_le hbdd (mem_image_of_mem _ (self_mem_Ici : (0 : ℝ) ∈ Ici 0))
    simpa [HlsLean.Stability.cost, Real.zero_rpow (div_pos two_pos hq0).ne'] using h0
  have hle_inf : kappaSigned q ≤ 1 / q := by
    by_contra hgt
    push Not at hgt
    let ε : ℝ := kappaSigned q - 1 / q
    have hε : 0 < ε := sub_pos.mpr hgt
    have hexp : 0 < 2 - 2 / q := by
      have : 2 / q < 2 := (div_lt_iff₀ hq0).mpr (by linarith)
      linarith
    obtain ⟨s, hs⟩ := exists_gt (max (1 : ℝ)
      (max ((2 / ε) ^ (1 / (2 - 2 / q))) (2 / ε)))
    have hs1 : 1 < s := (le_max_left _ _).trans_lt hs
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    have hs_mem : s ∈ Ici (0 : ℝ) := hs_pos.le
    have hinf_le : kappaSigned q * (1 + s) ^ 2 ≤ HlsLean.Stability.cost q s (-1) :=
      (le_div_iff₀ (sq_pos_of_pos (by linarith))).mp
        (csInf_le hbdd (mem_image_of_mem _ hs_mem))
    have h1 : s ^ (2 / q) ≤ (ε / 2) * s ^ 2 := by
      have hs_pow : (2 / ε) ^ (1 / (2 - 2 / q)) < s :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
      have hpow := Real.rpow_lt_rpow (by positivity) hs_pow hexp
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one] at hpow
      have hmul : s ^ (2 - 2 / q) * s ^ (2 / q) = s ^ 2 := by
        rw [← Real.rpow_add hs_pos, show (2 - 2 / q) + 2 / q = 2 by ring, Real.rpow_two]
      have hdiv : 2 / ε * s ^ (2 / q) < s ^ 2 := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hs_pos _)
      have := mul_lt_mul_of_pos_left hdiv (half_pos hε)
      have hcancel : ε / 2 * (2 / ε * s ^ (2 / q)) = s ^ (2 / q) := by field_simp
      linarith
    have h2 : 1 - 1 / q ≤ (ε / 2) * s ^ 2 := by
      have hs_e : 2 / ε < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
      have h2s : 2 < s * ε := (div_lt_iff₀ hε).mp hs_e
      have hsq : s ≤ s ^ 2 := by nlinarith
      have : 1 ≤ (ε / 2) * s ^ 2 := by nlinarith
      have : 0 ≤ 1 / q := by positivity
      linarith
    unfold HlsLean.Stability.cost at hinf_le
    have h1s : s ^ 2 < (1 + s) ^ 2 := by nlinarith
    have hk_pos : 0 < kappaSigned q := kappaSigned_pos hq
    have hks : kappaSigned q * s ^ 2 = s ^ 2 / q + ε * s ^ 2 := by dsimp [ε]; ring
    have hmul_lt := mul_lt_mul_of_pos_left h1s hk_pos
    nlinarith
  unfold HlsLean.Stability.kappa
  rw [le_div_iff₀ hq0, le_min_iff]
  refine ⟨(le_div_iff₀ hq0).mp hle_inf, ?_⟩
  have h1q : (1 - 1 / q) * q = q - 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right hle_zero hq0.le]

/-- Global complex Mazur scalar lower bound `κ_signed(q) ‖M_q(u) - 1‖² ≤ b_q(u)`. -/
theorem kappaSigned_mul_le_mazurCostC {q : ℝ} (hq : 1 < q) (u : ℂ) :
    kappaSigned q * ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 ≤ mazurCostC q u := by
  have hq0 : 0 < q := by linarith
  rw [mazurCostC_eq_cost hq0, norm_mazur_sub_one_sq_eq_displacement hq0]
  have hall := (HlsLean.Stability.phase_extrema (l := kappaSigned q) hq).mpr ⟨kappaSigned_le_kappa hq, by
    intro s hs
    have hbdd : BddBelow ((fun t : ℝ => HlsLean.Stability.cost q t (-1) / (1 + t) ^ 2) '' Ici 0) :=
      ⟨HlsLean.Stability.kappa q / 2, by
        rintro _ ⟨t, ht, rfl⟩
        have hpos : 0 < (1 + t) ^ 2 := sq_pos_of_pos (by linarith [mem_Ici.mp ht])
        rw [le_div_iff₀ hpos]
        have hpc := (HlsLean.Stability.phase_cost hq ht (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).1
        rwa [show HlsLean.Stability.displacement t (-1) = (1 + t) ^ 2 by
          unfold HlsLean.Stability.displacement; ring] at hpc⟩
    have hpos : 0 < (1 + s) ^ 2 := sq_pos_of_pos (by linarith)
    exact (le_div_iff₀ hpos).mp (csInf_le hbdd (mem_image_of_mem _ hs))⟩
  exact hall (‖u‖ ^ (q / 2)) (Real.rpow_nonneg (norm_nonneg _) _) (phaseCos u) (phaseCos_mem_Icc u)

/-- Global nonnegative Mazur scalar lower bound `κ(q) ‖M_q(u) - 1‖² ≤ b_q(u)` for `u ≥ 0`. -/
theorem kappa_mul_le_mazurCostC_of_nonneg {q : ℝ} (hq : 1 < q) {u : ℝ} (hu : 0 ≤ u) :
    HlsLean.Stability.kappa q * ‖HlsLean.Stability.mazur q (u : ℂ) - 1‖ ^ 2 ≤
      mazurCostC q (u : ℂ) := by
  have hq0 : 0 < q := by linarith
  rw [mazurCostC_eq_cost hq0, norm_mazur_sub_one_sq_eq_displacement hq0]
  have hcos : phaseCos (u : ℂ) = 1 := by
    unfold phaseCos
    split_ifs with h0
    · rfl
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (fun he => h0 (by simp [← he]))
      simp [Complex.norm_real, Real.norm_of_nonneg hu, div_self hu_pos.ne']
  rw [hcos]
  exact (HlsLean.Stability.positive_cost hq (Real.rpow_nonneg (norm_nonneg _) _)).1

/-- Global upper bound `b_q(u) ≤ 2 ‖M_q(u) - 1‖²` for all `u : ℂ`. -/
theorem mazurCostC_le_two_mul {q : ℝ} (hq : 1 < q) (u : ℂ) :
    mazurCostC q u ≤ 2 * ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 := by
  have hq0 : 0 < q := by linarith
  rw [mazurCostC_eq_cost hq0, norm_mazur_sub_one_sq_eq_displacement hq0]
  exact (HlsLean.Stability.phase_cost hq (Real.rpow_nonneg (norm_nonneg _) _) (phaseCos_mem_Icc u)).2

/-- **Exact Deficit Identity (`eq:deficit-id`):**
For normalized perturbations `1 + h, 1 + k` on a probability coupling `(X, μ)`,
`1 - Re ∫ (1 + h)(1 + k) = ∫ b_p(1 + h) + ∫ b_r(1 + k) - Re ∫ h k`. -/
theorem deficit_eq_scalar_costs_sub_cross {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p r : ℝ} (hp : 1 < p) (hr : 1 < r)
    {h k : X → ℂ}
    (hh_int : Integrable h μ) (hk_int : Integrable k μ)
    (hh_p : Integrable (fun x => ‖1 + h x‖ ^ p) μ) (hk_r : Integrable (fun x => ‖1 + k x‖ ^ r) μ)
    (hh_unit : (∫ x, ‖1 + h x‖ ^ p ∂μ) = 1) (hk_unit : (∫ x, ‖1 + k x‖ ^ r ∂μ) = 1)
    (hhk_int : Integrable (fun x => h x * k x) μ) :
    1 - (∫ x, (1 + h x) * (1 + k x) ∂μ).re =
      (∫ x, mazurCostC p (1 + h x) ∂μ) + (∫ x, mazurCostC r (1 + k x) ∂μ) -
        (∫ x, h x * k x ∂μ).re := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  have hh_re_int : Integrable (fun x => (h x).re) μ := Complex.reCLM.integrable_comp hh_int
  have hk_re_int : Integrable (fun x => (k x).re) μ := Complex.reCLM.integrable_comp hk_int
  have h1 : (∫ x, mazurCostC p (1 + h x) ∂μ) = -(∫ x, (h x).re ∂μ) := by
    unfold mazurCostC
    have hre : ∀ x, ((1 + h x).re - 1) = (h x).re := fun x => by simp
    simp_rw [hre]
    have hdiv_int : Integrable (fun x => (‖1 + h x‖ ^ p - 1) / p) μ :=
      (hh_p.sub (integrable_const (1 : ℝ))).div_const p
    rw [integral_sub hdiv_int hh_re_int,
      integral_div, integral_sub hh_p (integrable_const (1 : ℝ)), hh_unit, integral_const,
      probReal_univ, one_smul, sub_self, zero_div, zero_sub]
  have h2 : (∫ x, mazurCostC r (1 + k x) ∂μ) = -(∫ x, (k x).re ∂μ) := by
    unfold mazurCostC
    have hre : ∀ x, ((1 + k x).re - 1) = (k x).re := fun x => by simp
    simp_rw [hre]
    have hdiv_int : Integrable (fun x => (‖1 + k x‖ ^ r - 1) / r) μ :=
      (hk_r.sub (integrable_const (1 : ℝ))).div_const r
    rw [integral_sub hdiv_int hk_re_int,
      integral_div, integral_sub hk_r (integrable_const (1 : ℝ)), hk_unit, integral_const,
      probReal_univ, one_smul, sub_self, zero_div, zero_sub]
  have hexp : (fun x => (1 + h x) * (1 + k x)) =
      fun x => (((1 : ℂ) + h x) + k x) + h x * k x := by
    funext x; ring
  have h1h : Integrable (fun x => (1 : ℂ) + h x) μ := (integrable_const (1 : ℂ)).add hh_int
  have h1hk : Integrable (fun x => ((1 : ℂ) + h x) + k x) μ := h1h.add hk_int
  rw [hexp, integral_add h1hk hhk_int, integral_add h1h hk_int,
    integral_add (integrable_const (1 : ℂ)) hh_int,
    integral_const, probReal_univ, one_smul]
  simp only [Complex.add_re, Complex.one_re]
  rw [h1, h2]
  have hre_h : (∫ x, h x ∂μ).re = ∫ x, (h x).re ∂μ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hh_int).symm
  have hre_k : (∫ x, k x ∂μ).re = ∫ x, (k x).re ∂μ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hk_int).symm
  rw [hre_h, hre_k]
  ring

/-! ### Elementary 1D Power Taylor Bounds & Pointwise Inverse-Mazur Remainder Bounds -/

private theorem rpow_one_add_taylor1 (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) →
      |(1 + t) ^ γ - (1 + γ * t)| ≤ C * t ^ 2 := by
  let M : ℝ := |γ * (γ - 1)| * max ((1 / 4 : ℝ) ^ (γ - 2)) ((9 / 4 : ℝ) ^ (γ - 2)) + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun s => (1 + s) ^ γ - (1 + γ * s)
  let g' : ℝ → ℝ := fun s => γ * (1 + s) ^ (γ - 1) - γ
  let g'' : ℝ → ℝ := fun s => γ * (γ - 1) * (1 + s) ^ (γ - 2)
  have hpos : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), 0 < 1 + s := fun s hs => by linarith [hs.1]
  have hd1 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt g (g' s) s := fun s hs => by
    have h1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := γ) (Or.inl (hpos s hs).ne')
    have h2 := ((hasDerivAt_id s).const_mul γ).const_add 1
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g']; ring
  have hd2 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt g' (g'' s) s := fun s hs => by
    have h1 := (((hasDerivAt_id s).const_add 1).rpow_const (p := γ - 1)
      (Or.inl (hpos s hs).ne')).const_mul γ
    refine (h1.sub (hasDerivAt_const s γ)).congr_deriv ?_
    dsimp [g'']; ring
  have hbd2 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |g'' s| ≤ M := fun s hs => by
    dsimp [g'']
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos s hs) _)]
    have hlo : (1 / 4 : ℝ) ≤ 1 + s := by linarith [hs.1]
    have hhi : 1 + s ≤ 9 / 4 := by linarith [hs.2]
    have hrp : (1 + s) ^ (γ - 2) ≤ max ((1 / 4 : ℝ) ^ (γ - 2)) ((9 / 4 : ℝ) ^ (γ - 2)) := by
      rcases le_total 0 (γ - 2) with hge | hle
      · exact (Real.rpow_le_rpow (hpos s hs).le hhi hge).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hle).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hrp (abs_nonneg (γ * (γ - 1)))
    dsimp [M]; linarith
  -- Bound |g'(s)| ≤ M * |s| on [-3/4, 5/4] via MVT
  have hbd1 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |g' s| ≤ M * |s| := fun s hs => by
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [← sub_zero (g' s), ← hg'0]
    have hseg : ∀ x ∈ Icc (min 0 s) (max 0 s), x ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) := fun x hx =>
      ⟨(le_min (by norm_num) hs.1).trans hx.1, hx.2.trans (max_le (by norm_num) hs.2)⟩
    rcases le_total 0 s with h0s | hs0
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
        (s := Icc 0 s) (C := M)
        (fun x hx => (hd2 x (hseg x (by simpa [min_eq_left h0s, max_eq_right h0s] using hx))).hasDerivWithinAt)
        (fun x hx => by
          simpa [Real.norm_eq_abs] using hbd2 x (hseg x (by simpa [min_eq_left h0s, max_eq_right h0s] using hx)))
        (convex_Icc 0 s) (left_mem_Icc.mpr h0s) (right_mem_Icc.mpr h0s)
      simpa [Real.norm_eq_abs, abs_of_nonneg h0s] using hmv
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
        (s := Icc s 0) (C := M)
        (fun x hx => (hd2 x (hseg x (by simpa [min_eq_right hs0, max_eq_left hs0] using hx))).hasDerivWithinAt)
        (fun x hx => by
          simpa [Real.norm_eq_abs] using hbd2 x (hseg x (by simpa [min_eq_right hs0, max_eq_left hs0] using hx)))
        (convex_Icc s 0) (right_mem_Icc.mpr hs0) (left_mem_Icc.mpr hs0)
      simpa [Real.norm_eq_abs] using hmv
  -- Bound |g(t)| ≤ (M * |t|) * |t| = M * t^2 via MVT on [0, t] or [t, 0]
  have hg0 : g 0 = 0 := by simp [g]
  change |g t| ≤ M * t ^ 2
  rw [← sub_zero (g t), ← hg0]
  have hseg : ∀ x ∈ Icc (min 0 t) (max 0 t), x ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) ∧ |x| ≤ |t| := fun x hx =>
    ⟨⟨(le_min (by norm_num) ht.1).trans hx.1, hx.2.trans (max_le (by norm_num) ht.2)⟩,
     by
      rcases le_total 0 t with h0t | ht0
      · rw [min_eq_left h0t, max_eq_right h0t] at hx
        rw [abs_of_nonneg hx.1, abs_of_nonneg h0t]; exact hx.2
      · rw [min_eq_right ht0, max_eq_left ht0] at hx
        rw [abs_of_nonpos hx.2, abs_of_nonpos ht0]; linarith [hx.1]⟩
  rcases le_total 0 t with h0t | ht0
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Icc 0 t) (C := M * |t|)
      (fun x hx => (hd1 x (hseg x (by simpa [min_eq_left h0t, max_eq_right h0t] using hx)).1).hasDerivWithinAt)
      (fun x hx => by
        have hmem := hseg x (by simpa [min_eq_left h0t, max_eq_right h0t] using hx)
        rw [Real.norm_eq_abs]
        exact (hbd1 x hmem.1).trans (mul_le_mul_of_nonneg_left hmem.2 hM.le))
      (convex_Icc 0 t) (left_mem_Icc.mpr h0t) (right_mem_Icc.mpr h0t)
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv
    exact hmv
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Icc t 0) (C := M * |t|)
      (fun x hx => (hd1 x (hseg x (by simpa [min_eq_right ht0, max_eq_left ht0] using hx)).1).hasDerivWithinAt)
      (fun x hx => by
        have hmem := hseg x (by simpa [min_eq_right ht0, max_eq_left ht0] using hx)
        rw [Real.norm_eq_abs]
        exact (hbd1 x hmem.1).trans (mul_le_mul_of_nonneg_left hmem.2 hM.le))
      (convex_Icc t 0) (right_mem_Icc.mpr ht0) (left_mem_Icc.mpr ht0)
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmv
    exact hmv

private theorem rpow_one_add_taylor2 (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) →
      |(1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)| ≤ C * |t| ^ 3 := by
  let M : ℝ := |γ * (γ - 1) * (γ - 2)| * max ((1 / 4 : ℝ) ^ (γ - 3)) ((9 / 4 : ℝ) ^ (γ - 3)) + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun t ht => ?_⟩
  let g : ℝ → ℝ := fun s => (1 + s) ^ γ - (1 + γ * s + γ * (γ - 1) / 2 * s ^ 2)
  let g' : ℝ → ℝ := fun s => γ * (1 + s) ^ (γ - 1) - (γ + γ * (γ - 1) * s)
  let g'' : ℝ → ℝ := fun s => γ * (γ - 1) * (1 + s) ^ (γ - 2) - γ * (γ - 1)
  let g''' : ℝ → ℝ := fun s => γ * (γ - 1) * (γ - 2) * (1 + s) ^ (γ - 3)
  have hpos : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), 0 < 1 + s := fun s hs => by linarith [hs.1]
  have hd1 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt g (g' s) s := fun s hs => by
    have h1 := ((hasDerivAt_id s).const_add 1).rpow_const (p := γ) (Or.inl (hpos s hs).ne')
    have h2 := (((hasDerivAt_id s).const_mul γ).const_add 1).add
      (((hasDerivAt_id s).pow 2).const_mul (γ * (γ - 1) / 2))
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g']; ring
  have hd2 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt g' (g'' s) s := fun s hs => by
    have h1 := (((hasDerivAt_id s).const_add 1).rpow_const (p := γ - 1)
      (Or.inl (hpos s hs).ne')).const_mul γ
    have h2 := ((hasDerivAt_id s).const_mul (γ * (γ - 1))).const_add γ
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g'']; ring
  have hd3 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt g'' (g''' s) s := fun s hs => by
    have h1 := (((hasDerivAt_id s).const_add 1).rpow_const (p := γ - 2)
      (Or.inl (hpos s hs).ne')).const_mul (γ * (γ - 1))
    refine (h1.sub (hasDerivAt_const s (γ * (γ - 1)))).congr_deriv ?_
    dsimp [g''']; ring
  have hbd3 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |g''' s| ≤ M := fun s hs => by
    dsimp [g''']
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hpos s hs) _)]
    have hlo : (1 / 4 : ℝ) ≤ 1 + s := by linarith [hs.1]
    have hhi : 1 + s ≤ 9 / 4 := by linarith [hs.2]
    have hrp : (1 + s) ^ (γ - 3) ≤ max ((1 / 4 : ℝ) ^ (γ - 3)) ((9 / 4 : ℝ) ^ (γ - 3)) := by
      rcases le_total 0 (γ - 3) with hge | hle
      · exact (Real.rpow_le_rpow (hpos s hs).le hhi hge).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hlo hle).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_left hrp (abs_nonneg (γ * (γ - 1) * (γ - 2)))
    dsimp [M]; linarith
  have mvt_zero : ∀ (f f' : ℝ → ℝ) (B : ℝ), 0 ≤ B → f 0 = 0 →
      (∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), HasDerivAt f (f' s) s) →
      (∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |f' s| ≤ B * |s| ^ 0 ∨ True) → True := fun _ _ _ _ _ _ _ => trivial
  -- Step 1: |g'' s| ≤ M * |s|
  have hbd2 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |g'' s| ≤ M * |s| := fun s hs => by
    have h0 : g'' 0 = 0 := by simp [g'']
    rw [← sub_zero (g'' s), ← h0]
    rcases le_total 0 s with h0s | hs0
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g'') (f' := g''')
        (s := Icc 0 s) (C := M)
        (fun x hx => (hd3 x ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩).hasDerivWithinAt)
        (fun x hx => by
          simpa [Real.norm_eq_abs] using hbd3 x ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩)
        (convex_Icc 0 s) (left_mem_Icc.mpr h0s) (right_mem_Icc.mpr h0s)
      simpa [Real.norm_eq_abs, abs_of_nonneg h0s] using hmv
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g'') (f' := g''')
        (s := Icc s 0) (C := M)
        (fun x hx => (hd3 x ⟨by linarith [hx.1, hs.1], by linarith [hx.2]⟩).hasDerivWithinAt)
        (fun x hx => by
          simpa [Real.norm_eq_abs] using hbd3 x ⟨by linarith [hx.1, hs.1], by linarith [hx.2]⟩)
        (convex_Icc s 0) (right_mem_Icc.mpr hs0) (left_mem_Icc.mpr hs0)
      simpa [Real.norm_eq_abs] using hmv
  -- Step 2: |g' s| ≤ M * |s|^2
  have hbd1 : ∀ s ∈ Icc (-(3 / 4 : ℝ)) (5 / 4), |g' s| ≤ M * |s| ^ 2 := fun s hs => by
    have h0 : g' 0 = 0 := by simp [g']
    rw [← sub_zero (g' s), ← h0]
    rcases le_total 0 s with h0s | hs0
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
        (s := Icc 0 s) (C := M * |s|)
        (fun x hx => (hd2 x ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          refine (hbd2 x ⟨by linarith [hx.1], by linarith [hx.2, hs.2]⟩).trans ?_
          rw [abs_of_nonneg hx.1, abs_of_nonneg h0s]
          exact mul_le_mul_of_nonneg_left hx.2 hM.le)
        (convex_Icc 0 s) (left_mem_Icc.mpr h0s) (right_mem_Icc.mpr h0s)
      rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at hmv
      exact hmv
    · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g') (f' := g'')
        (s := Icc s 0) (C := M * |s|)
        (fun x hx => (hd2 x ⟨by linarith [hx.1, hs.1], by linarith [hx.2]⟩).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          refine (hbd2 x ⟨by linarith [hx.1, hs.1], by linarith [hx.2]⟩).trans ?_
          rw [abs_of_nonpos hx.2, abs_of_nonpos hs0]
          exact mul_le_mul_of_nonneg_left (by linarith [hx.1]) hM.le)
        (convex_Icc s 0) (right_mem_Icc.mpr hs0) (left_mem_Icc.mpr hs0)
      rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq] at hmv
      exact hmv
  -- Step 3: |g t| ≤ M * |t|^3
  have h0 : g 0 = 0 := by simp [g]
  change |g t| ≤ M * |t| ^ 3
  rw [← sub_zero (g t), ← h0]
  rcases le_total 0 t with h0t | ht0
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Icc 0 t) (C := M * |t| ^ 2)
      (fun x hx => (hd1 x ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        refine (hbd1 x ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩).trans ?_
        rw [abs_of_nonneg hx.1, abs_of_nonneg h0t]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) hM.le)
      (convex_Icc 0 t) (left_mem_Icc.mpr h0t) (right_mem_Icc.mpr h0t)
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at hmv
    exact hmv
  · have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
      (s := Icc t 0) (C := M * |t| ^ 2)
      (fun x hx => (hd1 x ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        refine (hbd1 x ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩).trans ?_
        rw [abs_of_nonpos hx.2, abs_of_nonpos ht0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) 2) hM.le)
      (convex_Icc t 0) (right_mem_Icc.mpr ht0) (left_mem_Icc.mpr ht0)
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at hmv
    exact hmv

/-- **Pointwise Second-Order Taylor Expansion of `b_q(M_q⁻¹(1 + v))` (`tao_clarity_2` §6):**
For `‖v‖ ≤ 1/2`, `|b_q(M_q⁻¹(1 + v)) - (d_q (Re v)² + (1/2)(Im v)²)| ≤ C_q ‖v‖³`. -/
theorem mazurCostC_inv_taylor {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
      |mazurCostC q (HlsLean.Stability.radial (2 / q) (1 + v)) -
        (HlsLean.Stability.dq q * v.re ^ 2 + (1 / 2 : ℝ) * v.im ^ 2)| ≤ C * ‖v‖ ^ 3 := by
  have hq0 : 0 < q := by linarith
  let γ : ℝ := 1 / q - 1 / 2
  obtain ⟨C0, hC0, hT⟩ := rpow_one_add_taylor2 γ
  let C : ℝ := 24 * C0 + |γ| + 12 * |γ * (γ - 1)| + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun v hv => ?_⟩
  let x : ℝ := v.re
  let y : ℝ := v.im
  let r : ℝ := ‖v‖
  have hr : 0 ≤ r := norm_nonneg v
  have hx_le : |x| ≤ r := Complex.abs_re_le_norm v
  have hy_le : |y| ≤ r := Complex.abs_im_le_norm v
  have hsq : x ^ 2 + y ^ 2 = r ^ 2 := by
    dsimp [x, y, r]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  let t : ℝ := 2 * x + r ^ 2
  have hnorm1 : ‖1 + v‖ ^ 2 = 1 + t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    dsimp [t, x, y] at hsq ⊢
    linarith
  have ht_abs : |t| ≤ (5 / 2 : ℝ) * r := by
    dsimp [t]
    calc |2 * x + r ^ 2| ≤ |2 * x| + |r ^ 2| := abs_add_le _ _
      _ = 2 * |x| + r ^ 2 := by rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg r)]
      _ ≤ 2 * r + (1 / 2) * r := by nlinarith
      _ = (5 / 2 : ℝ) * r := by ring
  have ht_mem : t ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) := by
    have h1 := abs_le.mp ht_abs
    constructor <;> nlinarith [abs_le.mp hx_le]
  have h1t_pos : 0 < 1 + t := by linarith [ht_mem.1]
  -- Evaluate mazurCostC q (radial (2/q) (1 + v))
  have hrad_norm : ‖HlsLean.Stability.radial (2 / q) (1 + v)‖ ^ q = 1 + t := by
    rw [HlsLean.Stability.norm_radial (div_pos two_pos hq0),
      ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hq0.ne', Real.rpow_two, hnorm1]
  have hrad_re : (HlsLean.Stability.radial (2 / q) (1 + v)).re = (1 + t) ^ γ * (1 + x) := by
    unfold HlsLean.Stability.radial
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.one_re]
    congr 1
    rw [← hnorm1, ← Real.rpow_two ‖1 + v‖, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [γ]; ring
  have hcost_eq :
      mazurCostC q (HlsLean.Stability.radial (2 / q) (1 + v)) -
        (HlsLean.Stability.dq q * x ^ 2 + (1 / 2 : ℝ) * y ^ 2) =
      -((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)) * (1 + x) -
      (γ * x * r ^ 2 + γ * (γ - 1) / 2 * (4 * x * r ^ 2 + r ^ 4 + x * t ^ 2)) := by
    unfold mazurCostC HlsLean.Stability.dq
    rw [hrad_norm, hrad_re]
    have hγ : γ = 1 / q - 1 / 2 := rfl
    rw [hγ]
    have htsub : t = 2 * x + (x ^ 2 + y ^ 2) := by rw [hsq]
    field_simp
    linear_combination (-4 * q ^ 2) * hsq
  rw [hcost_eq]
  have hrem1 : |((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)) * (1 + x)| ≤
      24 * C0 * r ^ 3 := by
    rw [abs_mul]
    have h1x : |1 + x| ≤ 3 / 2 := by
      have := abs_le.mp hx_le
      rw [abs_le]; constructor <;> linarith
    have ht3 : |t| ^ 3 ≤ (5 / 2 : ℝ) ^ 3 * r ^ 3 := by
      have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 3
      rwa [mul_pow] at this
    calc |((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2))| * |1 + x|
        ≤ (C0 * |t| ^ 3) * (3 / 2) := mul_le_mul (hT t ht_mem) h1x (abs_nonneg _) (by positivity)
      _ ≤ (C0 * ((5 / 2 : ℝ) ^ 3 * r ^ 3)) * (3 / 2) := by gcongr
      _ ≤ 24 * C0 * r ^ 3 := by
        have : (5 / 2 : ℝ) ^ 3 * (3 / 2) ≤ 24 := by norm_num
        nlinarith [pow_nonneg hr 3]
  have hrem2 : |γ * x * r ^ 2 + γ * (γ - 1) / 2 * (4 * x * r ^ 2 + r ^ 4 + x * t ^ 2)| ≤
      (|γ| + 12 * |γ * (γ - 1)|) * r ^ 3 := by
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
      calc |γ| * |x| * r ^ 2 ≤ |γ| * r * r ^ 2 := by gcongr
        _ = |γ| * r ^ 3 := by ring
    · rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have hmid : |4 * x * r ^ 2 + r ^ 4 + x * t ^ 2| ≤ 12 * r ^ 3 := by
        have h1 : |4 * x * r ^ 2| ≤ 4 * r ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos four_pos, abs_of_nonneg (sq_nonneg r)]
          calc 4 * |x| * r ^ 2 ≤ 4 * r * r ^ 2 := by gcongr
            _ = 4 * r ^ 3 := by ring
        have h2 : |r ^ 4| ≤ r ^ 3 := by
          rw [abs_of_nonneg (pow_nonneg hr 4)]
          calc r ^ 4 = r * r ^ 3 := by ring
            _ ≤ 1 * r ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr 3)
            _ = r ^ 3 := one_mul _
        have h3 : |x * t ^ 2| ≤ 7 * r ^ 3 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
          have ht2 : t ^ 2 ≤ (25 / 4 : ℝ) * r ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
            rw [sq_abs, mul_pow] at this
            calc t ^ 2 ≤ (5 / 2 : ℝ) ^ 2 * r ^ 2 := this
              _ = (25 / 4 : ℝ) * r ^ 2 := by ring
          calc |x| * t ^ 2 ≤ r * ((25 / 4 : ℝ) * r ^ 2) := mul_le_mul hx_le ht2 (sq_nonneg _) hr
            _ = (25 / 4 : ℝ) * r ^ 3 := by ring
            _ ≤ 7 * r ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr 3)
        exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
          (by ring)
      have hmul_mid := mul_le_mul_of_nonneg_left hmid (div_nonneg (abs_nonneg (γ * (γ - 1))) zero_le_two)
      have hle2 : |γ * (γ - 1)| / 2 * (12 * r ^ 3) ≤ 12 * |γ * (γ - 1)| * r ^ 3 := by
        calc |γ * (γ - 1)| / 2 * (12 * r ^ 3) = 6 * (|γ * (γ - 1)| * r ^ 3) := by ring
          _ ≤ 12 * (|γ * (γ - 1)| * r ^ 3) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (abs_nonneg _) (pow_nonneg hr 3))
          _ = 12 * |γ * (γ - 1)| * r ^ 3 := by ring
      exact hmul_mid.trans hle2
  have htri : |-((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)) * (1 + x) -
      (γ * x * r ^ 2 + γ * (γ - 1) / 2 * (4 * x * r ^ 2 + r ^ 4 + x * t ^ 2))| ≤
      |((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)) * (1 + x)| +
      |γ * x * r ^ 2 + γ * (γ - 1) / 2 * (4 * x * r ^ 2 + r ^ 4 + x * t ^ 2)| := by
    rw [sub_eq_add_neg, neg_mul]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
  calc |-((1 + t) ^ γ - (1 + γ * t + γ * (γ - 1) / 2 * t ^ 2)) * (1 + x) -
          (γ * x * r ^ 2 + γ * (γ - 1) / 2 * (4 * x * r ^ 2 + r ^ 4 + x * t ^ 2))|
      ≤ 24 * C0 * r ^ 3 + (|γ| + 12 * |γ * (γ - 1)|) * r ^ 3 := htri.trans (add_le_add hrem1 hrem2)
    _ ≤ C * r ^ 3 := by
      have hC_eq : 24 * C0 * r ^ 3 + (|γ| + 12 * |γ * (γ - 1)|) * r ^ 3 + r ^ 3 = C * r ^ 3 := by
        dsimp [C]; ring
      linarith [pow_nonneg hr 3]

/-- Tao's linear inverse-Mazur differential `A_q v = (2/q) Re v + i Im v`. -/
def linInvMazur (q : ℝ) (v : ℂ) : ℂ :=
  ((2 / q) * v.re : ℝ) + (v.im : ℂ) * Complex.I

/-- Nonlinear inverse-Mazur remainder `R_q(v) = M_q⁻¹(1 + v) - 1 - A_q v`. -/
def invMazurRem (q : ℝ) (v : ℂ) : ℂ :=
  HlsLean.Stability.radial (2 / q) (1 + v) - 1 - linInvMazur q v

/-- **Global Inverse-Mazur Remainder Bounds (`tao_clarity_2` lines 354–358):**
For every `q > 1`, there exists `C > 0` such that globally on `ℂ`:
1. `‖R_q(v)‖ ≤ C ‖v‖²`, AND
2. `‖R_q(v)‖ ≤ C ‖v‖^(2/q)` (for `1 < q < 2`) or `‖R_q(v)‖ ≤ C ‖v‖` (for `2 ≤ q`). -/
theorem invMazurRem_global_bounds {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ,
      ‖invMazurRem q v‖ ≤ C * ‖v‖ ^ 2 ∧
      ‖invMazurRem q v‖ ≤ C * (if q < 2 then ‖v‖ ^ (2 / q) else ‖v‖) := by
  have hq0 : 0 < q := by linarith
  let γ : ℝ := 1 / q - 1 / 2
  obtain ⟨C0, hC0, hT⟩ := rpow_one_add_taylor1 γ
  -- Small-ball quadratic bound on ‖v‖ ≤ 1/2
  have hsmall : ∀ v : ℂ, ‖v‖ ≤ 1 / 2 →
      ‖invMazurRem q v‖ ≤ (10 * C0 + 4 * |γ| + 1) * ‖v‖ ^ 2 := by
    intro v hv
    let x := v.re; let y := v.im; let r := ‖v‖
    have hr : 0 ≤ r := norm_nonneg v
    have hx : |x| ≤ r := Complex.abs_re_le_norm v
    have hy : |y| ≤ r := Complex.abs_im_le_norm v
    have hsq : x ^ 2 + y ^ 2 = r ^ 2 := by
      dsimp [x, y, r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    let t := 2 * x + r ^ 2
    have hnorm1 : ‖1 + v‖ ^ 2 = 1 + t := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      dsimp [t, x, y] at hsq ⊢; linarith
    have ht_abs : |t| ≤ (5 / 2 : ℝ) * r := by
      dsimp [t]
      calc |2 * x + r ^ 2| ≤ |2 * x| + |r ^ 2| := abs_add_le _ _
        _ = 2 * |x| + r ^ 2 := by rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg r)]
        _ ≤ 2 * r + (1 / 2) * r := by nlinarith
        _ = (5 / 2 : ℝ) * r := by ring
    have ht_mem : t ∈ Icc (-(3 / 4 : ℝ)) (5 / 4) := by
      have h1 := abs_le.mp ht_abs
      have h2 := abs_le.mp hx
      constructor <;> nlinarith [sq_nonneg (r - 1)]
    have hpow : ‖1 + v‖ ^ (2 / q - 1) = (1 + t) ^ γ := by
      rw [← hnorm1, ← Real.rpow_two ‖1 + v‖, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp [γ]; ring
    -- Split R_q(v) = ((1+t)^γ - (1 + γ t)) • (1 + v) + (γ r^2 + γ t v)
    have hR_eq : invMazurRem q v =
        (((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v) +
        ((γ * r ^ 2 : ℝ) : ℂ) + ((γ * t : ℝ) : ℂ) * v := by
      apply Complex.ext
      · simp only [invMazurRem, HlsLean.Stability.radial, linInvMazur, hpow,
          Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul, zero_mul, sub_zero,
          mul_zero, mul_one]
        dsimp [γ, t, x]; ring
      · simp only [invMazurRem, HlsLean.Stability.radial, linInvMazur, hpow,
          Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul, zero_mul, add_zero,
          mul_zero, mul_one, sub_zero, zero_add]
        dsimp [γ, t, y]; ring
    rw [hR_eq]
    have h1 : ‖(((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v)‖ ≤ 10 * C0 * r ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1v : ‖1 + v‖ ≤ 3 / 2 := by
        calc ‖1 + v‖ ≤ ‖(1 : ℂ)‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
          _ = 3 / 2 := by norm_num
      have ht2 : t ^ 2 ≤ (25 / 4 : ℝ) * r ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        rw [sq_abs, mul_pow] at this; nlinarith
      calc |(1 + t) ^ γ - (1 + γ * t)| * ‖1 + v‖
          ≤ (C0 * t ^ 2) * (3 / 2) := mul_le_mul (hT t ht_mem) h1v (norm_nonneg _) (by positivity)
        _ ≤ (C0 * ((25 / 4 : ℝ) * r ^ 2)) * (3 / 2) := by gcongr
        _ ≤ 10 * C0 * r ^ 2 := by nlinarith [sq_nonneg r]
    have h2 : ‖((γ * r ^ 2 : ℝ) : ℂ)‖ ≤ |γ| * r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    have h3 : ‖((γ * t : ℝ) : ℂ) * v‖ ≤ 3 * |γ| * r ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      change |γ| * |t| * r ≤ 3 * |γ| * r ^ 2
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_abs (abs_nonneg γ)) hr
      nlinarith [sq_nonneg r, abs_nonneg γ]
    have htri1 := norm_add_le ((((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v)) ((γ * r ^ 2 : ℝ) : ℂ)
    calc ‖(((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v) + ((γ * r ^ 2 : ℝ) : ℂ) +
            ((γ * t : ℝ) : ℂ) * v‖
        ≤ ‖(((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v) + ((γ * r ^ 2 : ℝ) : ℂ)‖ +
            ‖((γ * t : ℝ) : ℂ) * v‖ := norm_add_le _ _
      _ ≤ ‖(((1 + t) ^ γ - (1 + γ * t)) : ℝ) • (1 + v)‖ + ‖((γ * r ^ 2 : ℝ) : ℂ)‖ +
            ‖((γ * t : ℝ) : ℂ) * v‖ := by linarith
      _ ≤ 10 * C0 * r ^ 2 + |γ| * r ^ 2 + 3 * |γ| * r ^ 2 := by linarith
      _ ≤ (10 * C0 + 4 * |γ| + 1) * r ^ 2 := by nlinarith [sq_nonneg r]
  -- Large-argument bound on ‖v‖ ≥ 1/2
  let K_small : ℝ := 10 * C0 + 4 * |γ| + 1
  let K_lin : ℝ := 2 + (2 / q + 1)
  have hKlin_nn : 0 ≤ K_lin := by dsimp [K_lin]; positivity
  let K_big : ℝ := (3 : ℝ) ^ (2 / q) * 4 + K_lin * 4 + 1
  let C : ℝ := max K_small K_big
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < K_small) (le_max_left _ _)
  refine ⟨C, hC, fun v => ?_⟩
  rcases le_or_gt ‖v‖ (1 / 2) with hv | hv
  · have h1 : ‖invMazurRem q v‖ ≤ C * ‖v‖ ^ 2 :=
      (hsmall v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    refine ⟨h1, h1.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    split_ifs with hq2
    · -- ‖v‖ ≤ 1/2 < 1 and 2/q < 2, so ‖v‖^2 ≤ ‖v‖^(2/q)
      have h2q : 2 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
      rw [← Real.rpow_two ‖v‖]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg v) (by linarith) (by positivity) h2q
    · nlinarith [norm_nonneg v]
  · -- ‖v‖ > 1/2: bound ‖radial (2/q) (1 + v)‖ ≤ (3 ‖v‖)^(2/q) and ‖1 + A_q v‖ ≤ K_lin ‖v‖
    have hr : 0 < ‖v‖ := by linarith
    have h1v : ‖1 + v‖ ≤ 3 * ‖v‖ := by
      calc ‖1 + v‖ ≤ ‖(1 : ℂ)‖ + ‖v‖ := norm_add_le _ _
        _ = 1 + ‖v‖ := by rw [norm_one]
        _ ≤ 3 * ‖v‖ := by linarith
    have hrad : ‖HlsLean.Stability.radial (2 / q) (1 + v)‖ ≤ (3 : ℝ) ^ (2 / q) * ‖v‖ ^ (2 / q) := by
      rw [HlsLean.Stability.norm_radial (div_pos two_pos hq0)]
      calc ‖1 + v‖ ^ (2 / q) ≤ (3 * ‖v‖) ^ (2 / q) :=
            Real.rpow_le_rpow (norm_nonneg _) h1v (by positivity)
        _ = (3 : ℝ) ^ (2 / q) * ‖v‖ ^ (2 / q) := Real.mul_rpow (by norm_num) hr.le
    have hlin : ‖(1 : ℂ) + linInvMazur q v‖ ≤ K_lin * ‖v‖ := by
      have hA : ‖linInvMazur q v‖ ≤ (2 / q + 1) * ‖v‖ := by
        unfold linInvMazur
        calc ‖((2 / q * v.re : ℝ) : ℂ) + (v.im : ℂ) * Complex.I‖
            ≤ ‖((2 / q * v.re : ℝ) : ℂ)‖ + ‖(v.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |2 / q * v.re| + |v.im| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (2 / q) * ‖v‖ + ‖v‖ := by
              rw [abs_mul, abs_of_pos (div_pos two_pos hq0)]
              have := Complex.abs_re_le_norm v
              have := Complex.abs_im_le_norm v
              nlinarith [div_pos two_pos hq0]
          _ = (2 / q + 1) * ‖v‖ := by ring
      calc ‖(1 : ℂ) + linInvMazur q v‖ ≤ ‖(1 : ℂ)‖ + ‖linInvMazur q v‖ := norm_add_le _ _
        _ ≤ 2 * ‖v‖ + (2 / q + 1) * ‖v‖ := by rw [norm_one]; linarith
        _ = K_lin * ‖v‖ := by dsimp [K_lin]; ring
    have htri : ‖invMazurRem q v‖ ≤ (3 : ℝ) ^ (2 / q) * ‖v‖ ^ (2 / q) + K_lin * ‖v‖ := by
      have heq : invMazurRem q v =
          HlsLean.Stability.radial (2 / q) (1 + v) - ((1 : ℂ) + linInvMazur q v) := by
        unfold invMazurRem; ring
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add hrad hlin)
    -- Compare ‖v‖^(2/q) and ‖v‖ with ‖v‖^2 (and the piecewise target) on ‖v‖ > 1/2
    have h2v_ge1 : 1 ≤ 2 * ‖v‖ := by linarith
    have hpow_le_sq : ‖v‖ ^ (2 / q) ≤ 4 * ‖v‖ ^ 2 := by
      have h2q : 2 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
      have h1 : (2 * ‖v‖) ^ (2 / q) ≤ (2 * ‖v‖) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2v_ge1 h2q
      rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_two hr.le, Real.rpow_two, Real.rpow_two] at h1
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / q) := Real.one_le_rpow one_le_two (by positivity)
      nlinarith [Real.rpow_nonneg hr.le (2 / q)]
    have hv_le_sq : ‖v‖ ≤ 2 * ‖v‖ ^ 2 := by nlinarith
    have hKbig_le : K_big ≤ C := le_max_right _ _
    have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ (2 / q) := Real.rpow_nonneg (by norm_num) (2 / q)
    constructor
    · calc ‖invMazurRem q v‖
          ≤ (3 : ℝ) ^ (2 / q) * (4 * ‖v‖ ^ 2) + K_lin * (2 * ‖v‖ ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hpow_le_sq h3_nn,
              mul_le_mul_of_nonneg_left hv_le_sq hKlin_nn]
        _ ≤ K_big * ‖v‖ ^ 2 := by
            dsimp [K_big]
            nlinarith [sq_nonneg ‖v‖, hKlin_nn, h3_nn]
        _ ≤ C * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hKbig_le (sq_nonneg _)
    · split_ifs with hq2
      · -- 1 < q < 2: 1 < 2/q, so ‖v‖ ≤ 2^(2/q) * ‖v‖^(2/q) ≤ 4 * ‖v‖^(2/q)
        have h1_lt : 1 < 2 / q := (one_lt_div hq0).mpr hq2
        have h2q_le2 : 2 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
        have hv_le : ‖v‖ ≤ 4 * ‖v‖ ^ (2 / q) := by
          have h1 : (2 * ‖v‖) ^ (1 : ℝ) ≤ (2 * ‖v‖) ^ (2 / q) :=
            Real.rpow_le_rpow_of_exponent_le h2v_ge1 h1_lt.le
          rw [Real.rpow_one, Real.mul_rpow zero_le_two hr.le] at h1
          have h2le : (2 : ℝ) ^ (2 / q) ≤ 4 := by
            calc (2 : ℝ) ^ (2 / q) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two h2q_le2
              _ = 4 := by norm_num
          nlinarith [Real.rpow_nonneg hr.le (2 / q)]
        calc ‖invMazurRem q v‖
            ≤ (3 : ℝ) ^ (2 / q) * ‖v‖ ^ (2 / q) + K_lin * (4 * ‖v‖ ^ (2 / q)) := by
              linarith [mul_le_mul_of_nonneg_left hv_le hKlin_nn]
          _ ≤ K_big * ‖v‖ ^ (2 / q) := by
              dsimp [K_big]
              nlinarith [Real.rpow_nonneg hr.le (2 / q), h3_nn, hKlin_nn]
          _ ≤ C * ‖v‖ ^ (2 / q) := mul_le_mul_of_nonneg_right hKbig_le (Real.rpow_nonneg hr.le _)
      · -- q ≥ 2: 2/q ≤ 1, so ‖v‖^(2/q) ≤ 2 * ‖v‖
        have h2q_le1 : 2 / q ≤ 1 := (div_le_one hq0).mpr (le_of_not_gt hq2)
        have hpow_le : ‖v‖ ^ (2 / q) ≤ 2 * ‖v‖ := by
          have h1 : (2 * ‖v‖) ^ (2 / q) ≤ (2 * ‖v‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2v_ge1 h2q_le1
          rw [Real.rpow_one, Real.mul_rpow zero_le_two hr.le] at h1
          have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / q) := Real.one_le_rpow one_le_two (by positivity)
          nlinarith [Real.rpow_nonneg hr.le (2 / q)]
        calc ‖invMazurRem q v‖
            ≤ (3 : ℝ) ^ (2 / q) * (2 * ‖v‖) + K_lin * ‖v‖ := by
              linarith [mul_le_mul_of_nonneg_left hpow_le h3_nn]
          _ ≤ K_big * ‖v‖ := by
              dsimp [K_big]
              nlinarith [hr, h3_nn, hKlin_nn]
          _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hKbig_le hr.le

/-! ### Tao's Single Relaxed Second Variation (`tao_clarity_2` §6, `eq:liminf-decomp`) -/

/-- Elementary weak lower semicontinuity of squared `L^2` norms: if `∫ u_j φ → ∫ W φ` for `φ = W`,
then `∫ W² - δ ≤ ∫ u_j²` eventually for every `δ > 0`. -/
theorem weak_sq_lsc {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {W : X → ℝ}
    (hu : ∀ j, MemLp (u j) 2 μ) (hW : MemLp W 2 μ)
    (hweak : Tendsto (fun j => ∫ x, u j x * W x ∂μ) atTop (𝓝 (∫ x, W x ^ 2 ∂μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, (∫ x, W x ^ 2 ∂μ) - δ ≤ ∫ x, u j x ^ 2 ∂μ := by
  have hlim : Tendsto (fun j => 2 * (∫ x, u j x * W x ∂μ) - ∫ x, W x ^ 2 ∂μ)
      atTop (𝓝 (∫ x, W x ^ 2 ∂μ)) := by
    have h := (hweak.const_mul 2).sub (tendsto_const_nhds (x := ∫ x, W x ^ 2 ∂μ))
    simpa [two_mul] using h
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with j hj
  have hnn : 0 ≤ ∫ x, (u j x - W x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (∫ x, (u j x - W x) ^ 2 ∂μ) =
      (∫ x, u j x ^ 2 ∂μ) - 2 * (∫ x, u j x * W x ∂μ) + (∫ x, W x ^ 2 ∂μ) := by
    have h1 : Integrable (fun x => u j x ^ 2) μ := (hu j).integrable_sq
    have h2 : Integrable (fun x => 2 * (u j x * W x)) μ := ((hu j).integrable_mul hW).const_mul 2
    have h3 : Integrable (fun x => W x ^ 2) μ := hW.integrable_sq
    have hsub : Integrable (fun x => u j x ^ 2 - 2 * (u j x * W x)) μ := h1.sub h2
    have hpt : (fun x => (u j x - W x) ^ 2) = fun x => (u j x ^ 2 - 2 * (u j x * W x)) + W x ^ 2 := by
      funext x; ring
    rw [hpt, integral_add hsub h3, integral_sub h1 h2, integral_const_mul]
  linarith

/-- Shrinking-set `L^1` tail vanishing: if `f ∈ L^1(μ)` is nonnegative on a finite measure space
and `μ.real (E j) → 0`, then `∫_{E j} f ∂μ → 0`. -/
theorem setIntegral_tendsto_zero_of_measure_tendsto_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : Integrable f μ)
    {E : ℕ → Set X} (hEm : ∀ j, MeasurableSet (E j))
    (hE0 : Tendsto (fun j => μ.real (E j)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in E j, f x ∂μ) atTop (𝓝 0) := by
  let fm : X → ℝ := hf.aemeasurable.mk f
  let g : X → ℝ := fun x => max (fm x) 0
  have hgm : Measurable g := (hf.aemeasurable.measurable_mk).max measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hf.aemeasurable.ae_eq_mk] with x hx
    dsimp [g, fm]
    rw [← hx, max_eq_left (hf_nn x)]
  have hg_int : Integrable g μ := hf.congr hfg
  let tail : ℕ → X → ℝ := fun M x => Set.indicator {y | (M : ℝ) < g y} g x
  have htail_m : ∀ M, Measurable (tail M) := fun M =>
    hgm.indicator (measurableSet_lt measurable_const hgm)
  have htail_nn : ∀ M x, 0 ≤ tail M x := fun M x =>
    Set.indicator_nonneg (fun y _ => hg_nn y) x
  have htail_le : ∀ M x, tail M x ≤ g x := fun M x => by
    dsimp [tail]
    by_cases hx : x ∈ {y | (M : ℝ) < g y}
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hg_nn x
  have htail_int : ∀ M, Integrable (tail M) μ := fun M =>
    hg_int.mono' (htail_m M).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (htail_nn M x)]
        exact htail_le M x)
  have htail_zero : Tendsto (fun M : ℕ => ∫ x, tail M x ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence g
      (fun M => (htail_m M).aestronglyMeasurable) hg_int
      (fun M => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (htail_nn M x)]
        exact htail_le M x)
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (g x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_
    dsimp [tail]
    have hnot : x ∉ {y | (M : ℝ) < g y} := by
      change ¬ ((M : ℝ) < g x)
      have : (N : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    exact Set.indicator_of_notMem hnot g
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (htail_zero.eventually (gt_mem_nhds (half_pos hε))).exists
  have hE_mul : Tendsto (fun j => (M : ℝ) * μ.real (E j)) atTop (𝓝 0) := by
    simpa using hE0.const_mul (M : ℝ)
  rw [Metric.tendsto_atTop] at hE_mul
  obtain ⟨N₀, hN₀⟩ := hE_mul (ε / 2) (half_pos hε)
  refine ⟨N₀, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (hEm j) fun x _ => hf_nn x)]
  have hcongr : (∫ x in E j, f x ∂μ) = ∫ x in E j, g x ∂μ :=
    setIntegral_congr_ae (hEm j) (hfg.mono fun x hx _ => hx)
  rw [hcongr]
  have hpt : ∀ x, g x ≤ (M : ℝ) + tail M x := fun x => by
    dsimp [tail]
    by_cases hx : x ∈ {y | (M : ℝ) < g y}
    · rw [Set.indicator_of_mem hx]; linarith [Nat.cast_nonneg (α := ℝ) M]
    · rw [Set.indicator_of_notMem hx]
      have hle : g x ≤ (M : ℝ) := not_lt.mp hx
      linarith
  have hconst_int : Integrable (fun _ : X => (M : ℝ)) (μ.restrict (E j)) :=
    integrableOn_const (hs := measure_ne_top μ _)
  have hle1 : (∫ x in E j, g x ∂μ) ≤ ∫ x in E j, ((M : ℝ) + tail M x) ∂μ :=
    integral_mono hg_int.integrableOn (hconst_int.add (htail_int M).integrableOn) hpt
  rw [integral_add hconst_int (htail_int M).integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm (μ.real (E j)) (M : ℝ)] at hle1
  have hle2 : (∫ x in E j, tail M x ∂μ) ≤ ∫ x, tail M x ∂μ :=
    setIntegral_le_integral (htail_int M) (Filter.Eventually.of_forall (htail_nn M))
  have hsmall := hN₀ j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg M) measureReal_nonneg)] at hsmall
  linarith

/-- Cutting off an `L^2`-bounded sequence on `{‖w_j‖ > √ε_j}` (where `ε_j → 0⁺`) preserves
weak convergence in `L^2(μ)`. -/
theorem weak_cutoff_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ]
    {u : ℕ → X → ℝ} {w : ℕ → X → ℂ} {ε : ℕ → ℝ} {φ : X → ℝ} {L α : ℝ}
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hu_mem : ∀ j, MemLp (u j) 2 μ) (hw_mem : ∀ j, MemLp (w j) 2 μ)
    (hu_le : ∀ j x, |u j x| ≤ ‖w j x‖ / ε j)
    (hφ_mem : MemLp φ 2 μ)
    (hmass : Tendsto (fun j => (∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) atTop (𝓝 α))
    (hweak : Tendsto (fun j => ∫ x, u j x * φ x ∂μ) atTop (𝓝 L)) :
    Tendsto (fun j =>
      ∫ x, (Set.indicator {y | ‖w j y‖ ≤ Real.sqrt (ε j)} (u j) x) * φ x ∂μ) atTop (𝓝 L) := by
  let wm : ℕ → X → ℝ := fun j => (hw_mem j).aestronglyMeasurable.norm.aemeasurable.mk (fun x => ‖w j x‖)
  let B : ℕ → Set X := fun j => {y : X | Real.sqrt (ε j) < wm j y}
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    measurableSet_lt measurable_const ((hw_mem j).aestronglyMeasurable.norm.aemeasurable.measurable_mk)
  have hB_ae : ∀ j, {y : X | ‖w j y‖ ≤ Real.sqrt (ε j)}ᶜ =ᵐ[μ] B j := fun j => by
    filter_upwards [(hw_mem j).aemeasurable.norm.ae_eq_mk] with x hx
    change (¬ ‖w j x‖ ≤ Real.sqrt (ε j)) = (Real.sqrt (ε j) < wm j x)
    rw [not_le, hx]
  -- By Markov, μ.real (B j) ≤ ε j * ((∫ ‖w j‖^2) / (ε j)^2) → 0
  have hB_zero : Tendsto (fun j => μ.real (B j)) atTop (𝓝 0) := by
    have htop : Tendsto (fun j => ε j * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2)) atTop (𝓝 0) := by
      simpa using hε_zero.mul hmass
    refine squeeze_zero (fun j => measureReal_nonneg) (fun j => ?_) htop
    have hmarkov : ε j * μ.real (B j) ≤ ∫ x, ‖w j x‖ ^ 2 ∂μ := by
      have h1 : (∫ x in B j, (ε j : ℝ) ∂μ) ≤ ∫ x in B j, ‖w j x‖ ^ 2 ∂μ := by
        refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top μ _))
          ((hw_mem j).norm.integrable_sq.integrableOn) ?_
        filter_upwards [ae_restrict_mem (hBm j), ae_restrict_of_ae (hw_mem j).aemeasurable.norm.ae_eq_mk]
          with x hxB hxmk
        have hlt : Real.sqrt (ε j) < ‖w j x‖ := by
          change Real.sqrt (ε j) < wm j x at hxB
          dsimp only [wm] at hxB
          rwa [← hxmk] at hxB
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
        rwa [Real.sq_sqrt (hε_pos j).le] at hsq
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (setIntegral_le_integral (hw_mem j).norm.integrable_sq
        (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    have hε2 : 0 < (ε j) ^ 2 := sq_pos_of_pos (hε_pos j)
    have hε_ne : ε j ≠ 0 := (hε_pos j).ne'
    have hdiv := div_le_div_of_nonneg_right hmarkov (hε_pos j).le
    rw [mul_div_cancel_left₀ _ hε_ne] at hdiv
    exact hdiv.trans_eq (by field_simp)
  -- Hence ∫_{B j} φ² → 0
  have hφ_tail : Tendsto (fun j => ∫ x in B j, φ x ^ 2 ∂μ) atTop (𝓝 0) :=
    setIntegral_tendsto_zero_of_measure_tendsto_zero (fun _ => sq_nonneg _) hφ_mem.integrable_sq hBm hB_zero
  -- Hence ∫_{B j} u_j * φ → 0 by Cauchy-Schwarz
  have hrem_zero : Tendsto (fun j => ∫ x in B j, u j x * φ x ∂μ) atTop (𝓝 0) := by
    have hbound_zero : Tendsto (fun j =>
        Real.sqrt ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) * Real.sqrt (∫ x in B j, φ x ^ 2 ∂μ))
        atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto α).comp hmass
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hφ_tail
      rw [Real.sqrt_zero] at h2
      simpa using h1.mul h2
    refine squeeze_zero_norm (fun j => ?_) hbound_zero
    rw [Real.norm_eq_abs]
    have hcs : |∫ x in B j, u j x * φ x ∂μ| ≤
        Real.sqrt (∫ x in B j, u j x ^ 2 ∂μ) * Real.sqrt (∫ x in B j, φ x ^ 2 ∂μ) := by
      calc |∫ x in B j, u j x * φ x ∂μ|
          ≤ ∫ x in B j, |u j x * φ x| ∂μ := abs_integral_le_integral_abs
        _ = ∫ x in B j, |u j x| * |φ x| ∂μ := by simp_rw [abs_mul]
        _ ≤ (∫ x in B j, |u j x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫ x in B j, |φ x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
            exact integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using ((hu_mem j).norm.restrict (B j)))
              (by simpa [Real.norm_eq_abs] using (hφ_mem.norm.restrict (B j)))
        _ = Real.sqrt (∫ x in B j, u j x ^ 2 ∂μ) * Real.sqrt (∫ x in B j, φ x ^ 2 ∂μ) := by
            simp_rw [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
    refine hcs.trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have h1 : (∫ x in B j, u j x ^ 2 ∂μ) ≤ ∫ x, u j x ^ 2 ∂μ :=
      setIntegral_le_integral (hu_mem j).integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    refine h1.trans ?_
    have h2 : (∫ x, u j x ^ 2 ∂μ) ≤ ∫ x, (‖w j x‖ ^ 2 / (ε j) ^ 2) ∂μ := by
      refine integral_mono (hu_mem j).integrable_sq ((hw_mem j).norm.integrable_sq.div_const _) fun x => ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hu_le j x) 2
      rwa [sq_abs, div_pow] at hsq
    rwa [integral_div] at h2
  -- Subtracting the vanishing tail from hweak gives the cutoff limit!
  have hsub : Tendsto (fun j => (∫ x, u j x * φ x ∂μ) - (∫ x in B j, u j x * φ x ∂μ)) atTop (𝓝 L) := by
    simpa using hweak.sub hrem_zero
  refine hsub.congr fun j => ?_
  have hint_prod : Integrable (fun x => u j x * φ x) μ := (hu_mem j).integrable_mul hφ_mem
  have hsplit := integral_add_compl (hBm j) hint_prod
  have hcompl_eq : (∫ x in (B j)ᶜ, u j x * φ x ∂μ) =
      ∫ x, Set.indicator {y | ‖w j y‖ ≤ Real.sqrt (ε j)} (u j) x * φ x ∂μ := by
    rw [← integral_indicator (hBm j).compl]
    refine integral_congr_ae ?_
    filter_upwards [hB_ae j] with x hx
    change (B j)ᶜ.indicator (fun y => u j y * φ y) x =
      {y | ‖w j y‖ ≤ Real.sqrt (ε j)}.indicator (u j) x * φ x
    have hiff : x ∈ (B j)ᶜ ↔ x ∈ {y | ‖w j y‖ ≤ Real.sqrt (ε j)} := by
      have : (x ∈ ({y | ‖w j y‖ ≤ Real.sqrt (ε j)}ᶜ : Set X)) = (x ∈ B j) := hx
      simp only [Set.mem_compl_iff] at this ⊢
      tauto
    by_cases hmem : x ∈ {y | ‖w j y‖ ≤ Real.sqrt (ε j)}
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem, zero_mul]
  linarith

/-- **Single-Slot Relaxed Second Variation (`tao_clarity_2` §6, `eq:liminf-decomp`):**
Given a sequence of normalized perturbations with Mazur displacements `w_j = M_q(1 + h_j) - 1`,
`ε_j → 0⁺`, limiting squared mass `‖w_j‖₂² / ε_j² → α`, and weak convergence of the scaled
re/im parts on `G_j = {‖w_j‖ ≤ √ε_j}` to `(W_re, W_im)`:
for any scalar cost constant `κ ≤ min (dq q) (1/2)` with `κ ‖M_q u - 1‖² ≤ b_q(u)`,
the normalized scalar cost satisfies the exact relaxed lower bound
`κ (α - ‖W‖₂²) + d_q ‖W_re‖₂² + (1/2) ‖W_im‖₂²` in the limit! -/
theorem slot_relaxed_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q κ α : ℝ} (hq : 1 < q)
    (hκ_dq : κ ≤ HlsLean.Stability.dq q) (hκ_half : κ ≤ 1 / 2)
    (hκ_pt : ∀ u : ℂ, κ * ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 ≤ mazurCostC q u)
    {h : ℕ → X → ℂ} {ε : ℕ → ℝ} {W_re W_im : X → ℝ}
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hw_mem : ∀ j, MemLp (fun x => HlsLean.Stability.mazur q (1 + h j x) - 1) 2 μ)
    (hcost_int : ∀ j, Integrable (fun x => mazurCostC q (1 + h j x)) μ)
    (hmass : Tendsto (fun j => (∫ x, ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ∂μ) / (ε j) ^ 2)
      atTop (𝓝 α))
    (hW_re : MemLp W_re 2 μ) (hW_im : MemLp W_im 2 μ)
    (hweak_re : Tendsto (fun j =>
      ∫ x, (Set.indicator {y | ‖HlsLean.Stability.mazur q (1 + h j y) - 1‖ ≤ Real.sqrt (ε j)}
        (fun y => (HlsLean.Stability.mazur q (1 + h j y) - 1).re / ε j) x) * W_re x ∂μ)
      atTop (𝓝 (∫ x, W_re x ^ 2 ∂μ)))
    (hweak_im : Tendsto (fun j =>
      ∫ x, (Set.indicator {y | ‖HlsLean.Stability.mazur q (1 + h j y) - 1‖ ≤ Real.sqrt (ε j)}
        (fun y => (HlsLean.Stability.mazur q (1 + h j y) - 1).im / ε j) x) * W_im x ∂μ)
      atTop (𝓝 (∫ x, W_im x ^ 2 ∂μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      κ * (α - ((∫ x, W_re x ^ 2 ∂μ) + (∫ x, W_im x ^ 2 ∂μ))) +
        HlsLean.Stability.dq q * (∫ x, W_re x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, W_im x ^ 2 ∂μ) - δ ≤
      (∫ x, mazurCostC q (1 + h j x) ∂μ) / (ε j) ^ 2 := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC, hTay⟩ := mazurCostC_inv_taylor hq
  let w := fun j x => HlsLean.Stability.mazur q (1 + h j x) - 1
  let G := fun j => {y : X | ‖w j y‖ ≤ Real.sqrt (ε j)}
  let u_re := fun j x => Set.indicator (G j) (fun y => (w j y).re / ε j) x
  let u_im := fun j x => Set.indicator (G j) (fun y => (w j y).im / ε j) x
  let wm : ℕ → X → ℝ := fun j => (hw_mem j).aestronglyMeasurable.norm.aemeasurable.mk (fun x => ‖w j x‖)
  let Gm : ℕ → Set X := fun j => {y : X | wm j y ≤ Real.sqrt (ε j)}
  have hGm : ∀ j, MeasurableSet (Gm j) := fun j =>
    measurableSet_le (hw_mem j).aestronglyMeasurable.norm.aemeasurable.measurable_mk measurable_const
  have hG_ae : ∀ j, G j =ᵐ[μ] Gm j := fun j => by
    filter_upwards [(hw_mem j).aemeasurable.norm.ae_eq_mk] with x hx
    change (‖w j x‖ ≤ Real.sqrt (ε j)) = (wm j x ≤ Real.sqrt (ε j))
    rw [hx]
  have hG_ind : ∀ j (f : X → ℝ), (Gm j).indicator f =ᵐ[μ] (G j).indicator f := fun j f => by
    filter_upwards [hG_ae j] with x hx
    have hiff : x ∈ Gm j ↔ x ∈ G j := by
      change (x ∈ G j) = (x ∈ Gm j) at hx
      exact eq_iff_iff.mp hx.symm
    by_cases hmem : x ∈ G j
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  have hu_re_mem : ∀ j, MemLp (u_re j) 2 μ := fun j => by
    have h1 : MemLp (fun y => (w j y).re) 2 μ := Complex.reCLM.comp_memLp' (hw_mem j)
    have hbase : MemLp (fun y => (w j y).re / ε j) 2 μ := by
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹
    exact (hbase.indicator (hGm j)).ae_eq (hG_ind j _)
  have hu_im_mem : ∀ j, MemLp (u_im j) 2 μ := fun j => by
    have h1 : MemLp (fun y => (w j y).im) 2 μ := Complex.imCLM.comp_memLp' (hw_mem j)
    have hbase : MemLp (fun y => (w j y).im / ε j) 2 μ := by
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹
    exact (hbase.indicator (hGm j)).ae_eq (hG_ind j _)
  have hδ1 : 0 < δ / 4 := by linarith
  -- Weak LSC on the good set G_j for both Re and Im parts
  have hlsc_re := weak_sq_lsc hu_re_mem hW_re hweak_re (δ := δ / (4 * (HlsLean.Stability.dq q - κ + 1)))
    (div_pos hδ (by linarith))
  have hlsc_im := weak_sq_lsc hu_im_mem hW_im hweak_im (δ := δ / (4 * ((1 / 2 : ℝ) - κ + 1)))
    (div_pos hδ (by linarith))
  -- Eventually √(ε j) ≤ 1/2 and C * √(ε j) * (mass_j) ≤ δ/4 and |κ * (mass_j - α)| ≤ δ/4
  have hsqrt_small : ∀ᶠ j in atTop, Real.sqrt (ε j) ≤ 1 / 2 := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hε_zero
    rw [Real.sqrt_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj using hj.le
  have herr_small : ∀ᶠ j in atTop,
      C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) ≤ δ / 4 := by
    have hsq0 : Tendsto (fun j => Real.sqrt (ε j)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hε_zero
      rwa [Real.sqrt_zero] at h0
    have h1 : Tendsto (fun j => C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2))
        atTop (𝓝 (C * 0 * α)) := (hsq0.const_mul C).mul hmass
    simp only [mul_zero, zero_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds hδ1)] with j hj using hj.le
  have hmass_close : ∀ᶠ j in atTop,
      κ * α - δ / 4 ≤ κ * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) := by
    have h1 := hmass.const_mul κ
    filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self (κ * α) hδ1))] with j hj using hj.le
  filter_upwards [hlsc_re, hlsc_im, hsqrt_small, herr_small, hmass_close] with
    j hj_re hj_im hj_sq hj_err hj_mass
  have hε2 : 0 < (ε j) ^ 2 := sq_pos_of_pos (hε_pos j)
  -- Pointwise lower bound:
  -- b_q(1 + h_j) ≥ κ ‖w_j‖² + 1_{G_j} * ((dq - κ) (Re w_j)² + (1/2 - κ) (Im w_j)² - C √ε_j ‖w_j‖²)
  have hpt : ∀ x,
      κ * ‖w j x‖ ^ 2 +
        ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
         ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2 -
         C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) ≤
      mazurCostC q (1 + h j x) := by
    intro x
    by_cases hx : x ∈ G j
    · have hle_half : ‖w j x‖ ≤ 1 / 2 := le_trans hx hj_sq
      have hinv : HlsLean.Stability.radial (2 / q) (1 + w j x) = 1 + h j x := by
        have hw1 : 1 + w j x = HlsLean.Stability.mazur q (1 + h j x) := by dsimp [w]; ring
        rw [hw1, HlsLean.Stability.mazur, show (2 / q : ℝ) = (q / 2)⁻¹ by rw [inv_div]]
        exact HlsLean.Stability.radial_inverse (half_pos hq0) (1 + h j x)
      have htay := hTay (w j x) hle_half
      rw [hinv] at htay
      have hlow := (abs_le.mp htay).1
      have hcube : ‖w j x‖ ^ 3 ≤ Real.sqrt (ε j) * ‖w j x‖ ^ 2 := by
        have hwx : ‖w j x‖ ≤ Real.sqrt (ε j) := hx
        have h2 : 0 ≤ ‖w j x‖ ^ 2 := sq_nonneg _
        calc ‖w j x‖ ^ 3 = ‖w j x‖ * ‖w j x‖ ^ 2 := by ring
          _ ≤ Real.sqrt (ε j) * ‖w j x‖ ^ 2 := mul_le_mul_of_nonneg_right hwx h2
      have hnorm_sq : (w j x).re ^ 2 + (w j x).im ^ 2 = ‖w j x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hure : (ε j) ^ 2 * u_re j x ^ 2 = (w j x).re ^ 2 := by
        dsimp [u_re]; rw [Set.indicator_of_mem hx, div_pow, mul_div_cancel₀ _ hε2.ne']
      have huim : (ε j) ^ 2 * u_im j x ^ 2 = (w j x).im ^ 2 := by
        dsimp [u_im]; rw [Set.indicator_of_mem hx, div_pow, mul_div_cancel₀ _ hε2.ne']
      rw [mul_assoc, hure, mul_assoc, huim]
      nlinarith
    · have hure : u_re j x = 0 := Set.indicator_of_notMem hx _
      have huim : u_im j x = 0 := Set.indicator_of_notMem hx _
      rw [hure, huim]
      have hbase := hκ_pt (1 + h j x)
      have hC_nn : 0 ≤ C * Real.sqrt (ε j) * ‖w j x‖ ^ 2 := by positivity
      dsimp [w] at hC_nn ⊢
      linarith
  -- Integrate the pointwise lower bound and divide by (ε j)^2
  have hw_sq_int : Integrable (fun x => ‖w j x‖ ^ 2) μ := (hw_mem j).norm.integrable_sq
  have hure_sq_int : Integrable (fun x => u_re j x ^ 2) μ := (hu_re_mem j).integrable_sq
  have huim_sq_int : Integrable (fun x => u_im j x ^ 2) μ := (hu_im_mem j).integrable_sq
  have hA : Integrable (fun x => κ * ‖w j x‖ ^ 2) μ := hw_sq_int.const_mul _
  have hB1 : Integrable (fun x => (HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2) μ :=
    hure_sq_int.const_mul _
  have hB2 : Integrable (fun x => ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) μ :=
    huim_sq_int.const_mul _
  have hB12 : Integrable (fun x =>
      (HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
      ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) μ := hB1.add hB2
  have hC1 : Integrable (fun x => C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) μ := hw_sq_int.const_mul _
  have hB : Integrable (fun x =>
      ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
       ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) -
      C * Real.sqrt (ε j) * ‖w j x‖ ^ 2) μ := hB12.sub hC1
  have hLHS_int : Integrable (fun x =>
      κ * ‖w j x‖ ^ 2 +
        (((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * u_re j x ^ 2 +
          ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * u_im j x ^ 2) -
         C * Real.sqrt (ε j) * ‖w j x‖ ^ 2)) μ := hA.add hB
  have hint := integral_mono hLHS_int (hcost_int j) hpt
  rw [integral_add hA hB, integral_sub hB12 hC1, integral_add hB1 hB2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hdiv := div_le_div_of_nonneg_right hint hε2.le
  have hdiv_lhs :
      (κ * (∫ x, ‖w j x‖ ^ 2 ∂μ) +
        ((HlsLean.Stability.dq q - κ) * (ε j) ^ 2 * (∫ x, u_re j x ^ 2 ∂μ) +
         ((1 / 2 : ℝ) - κ) * (ε j) ^ 2 * (∫ x, u_im j x ^ 2 ∂μ) -
         C * Real.sqrt (ε j) * (∫ x, ‖w j x‖ ^ 2 ∂μ))) / (ε j) ^ 2 =
      κ * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) +
        (HlsLean.Stability.dq q - κ) * (∫ x, u_re j x ^ 2 ∂μ) +
        ((1 / 2 : ℝ) - κ) * (∫ x, u_im j x ^ 2 ∂μ) -
        C * Real.sqrt (ε j) * ((∫ x, ‖w j x‖ ^ 2 ∂μ) / (ε j) ^ 2) := by
    have hε_ne : ε j ≠ 0 := (hε_pos j).ne'
    field_simp [hε_ne]
    ring
  rw [hdiv_lhs] at hdiv
  have hre_bd : (HlsLean.Stability.dq q - κ) * (∫ x, W_re x ^ 2 ∂μ) - δ / 4 ≤
      (HlsLean.Stability.dq q - κ) * (∫ x, u_re j x ^ 2 ∂μ) := by
    have hnn : 0 ≤ HlsLean.Stability.dq q - κ := sub_nonneg.mpr hκ_dq
    have hmul := mul_le_mul_of_nonneg_left hj_re hnn
    have hfrac : (HlsLean.Stability.dq q - κ) * (δ / (4 * (HlsLean.Stability.dq q - κ + 1))) ≤ δ / 4 := by
      have hden : 0 < HlsLean.Stability.dq q - κ + 1 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) four_pos]
      nlinarith
    linarith
  have him_bd : ((1 / 2 : ℝ) - κ) * (∫ x, W_im x ^ 2 ∂μ) - δ / 4 ≤
      ((1 / 2 : ℝ) - κ) * (∫ x, u_im j x ^ 2 ∂μ) := by
    have hnn : 0 ≤ (1 / 2 : ℝ) - κ := sub_nonneg.mpr hκ_half
    have hmul := mul_le_mul_of_nonneg_left hj_im hnn
    have hfrac : ((1 / 2 : ℝ) - κ) * (δ / (4 * ((1 / 2 : ℝ) - κ + 1))) ≤ δ / 4 := by
      have hden : 0 < (1 / 2 : ℝ) - κ + 1 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) four_pos]
      nlinarith
    linarith
  linarith

/-- **Single-Slot Relaxed Second Variation from Plain Weak Convergence (`tao_clarity_2` §6):**
Same exact relaxed lower bound as `slot_relaxed_liminf`, requiring ONLY ordinary weak convergence
of `(w_j / ε_j).re ⇀ W_re` and `(w_j / ε_j).im ⇀ W_im` in `L^2(μ)` (automatically transferring
to the `‖w_j‖ ≤ √ε_j` cutoff via `weak_cutoff_tendsto`!). -/
theorem slot_relaxed_liminf_of_weak {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q κ α : ℝ} (hq : 1 < q)
    (hκ_dq : κ ≤ HlsLean.Stability.dq q) (hκ_half : κ ≤ 1 / 2)
    (hκ_pt : ∀ u : ℂ, κ * ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 ≤ mazurCostC q u)
    {h : ℕ → X → ℂ} {ε : ℕ → ℝ} {W_re W_im : X → ℝ}
    (hε_pos : ∀ j, 0 < ε j) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hw_mem : ∀ j, MemLp (fun x => HlsLean.Stability.mazur q (1 + h j x) - 1) 2 μ)
    (hcost_int : ∀ j, Integrable (fun x => mazurCostC q (1 + h j x)) μ)
    (hmass : Tendsto (fun j => (∫ x, ‖HlsLean.Stability.mazur q (1 + h j x) - 1‖ ^ 2 ∂μ) / (ε j) ^ 2)
      atTop (𝓝 α))
    (hW_re : MemLp W_re 2 μ) (hW_im : MemLp W_im 2 μ)
    (hweak_re : Tendsto (fun j =>
      ∫ x, ((HlsLean.Stability.mazur q (1 + h j x) - 1).re / ε j) * W_re x ∂μ)
      atTop (𝓝 (∫ x, W_re x ^ 2 ∂μ)))
    (hweak_im : Tendsto (fun j =>
      ∫ x, ((HlsLean.Stability.mazur q (1 + h j x) - 1).im / ε j) * W_im x ∂μ)
      atTop (𝓝 (∫ x, W_im x ^ 2 ∂μ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      κ * (α - ((∫ x, W_re x ^ 2 ∂μ) + (∫ x, W_im x ^ 2 ∂μ))) +
        HlsLean.Stability.dq q * (∫ x, W_re x ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, W_im x ^ 2 ∂μ) - δ ≤
      (∫ x, mazurCostC q (1 + h j x) ∂μ) / (ε j) ^ 2 := by
  have hcut_re := weak_cutoff_tendsto hε_pos hε_zero
    (fun j => by
      have h1 : MemLp (fun x => (HlsLean.Stability.mazur q (1 + h j x) - 1).re) 2 μ :=
        Complex.reCLM.comp_memLp' (hw_mem j)
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹)
    hw_mem
    (fun j x => by
      rw [abs_div, abs_of_pos (hε_pos j)]
      exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (hε_pos j).le)
    hW_re hmass hweak_re
  have hcut_im := weak_cutoff_tendsto hε_pos hε_zero
    (fun j => by
      have h1 : MemLp (fun x => (HlsLean.Stability.mazur q (1 + h j x) - 1).im) 2 μ :=
        Complex.imCLM.comp_memLp' (hw_mem j)
      simpa [div_eq_inv_mul] using h1.const_mul (ε j)⁻¹)
    hw_mem
    (fun j x => by
      rw [abs_div, abs_of_pos (hε_pos j)]
      exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm _) (hε_pos j).le)
    hW_im hmass hweak_im
  exact slot_relaxed_liminf hq hκ_dq hκ_half hκ_pt hε_pos hε_zero hw_mem hcost_int
    hmass hW_re hW_im hcut_re hcut_im hδ

/-- **Local Bianchi–Egnell Exact-Constant Theorem (Complex & Real Cases, `tao_clarity_2` §6):**
Combines Tao's single relaxed second variation on both slots `p, r`, the linearized
interaction limit, and the centered spectral gap `σ < c₀ = √((p-1)(r-1))` (feeding directly
into `HlsLean.Stability.local_constant`) to establish the exact limiting constant
`c_loc = min {κ_p, κ_r, lowerRoot (dq p) (dq r) (2 σ / (p r)), (1 - c₀) / 2}`. -/
theorem local_bianchi_egnell_exact_constant
    {p r κ_p κ_r σ c₀ α₁ α₂ nr₁ nr₂ ni₁ ni₂ cr ci : ℝ}
    (hp : 1 < p) (hr : 1 < r)
    (hc₀ : 0 ≤ c₀) (hsum : α₁ + α₂ = 1)
    (hlost₁ : nr₁ ^ 2 + ni₁ ^ 2 ≤ α₁) (hlost₂ : nr₂ ^ 2 + ni₂ ^ 2 ≤ α₂)
    (hcross_re : cr ≤ σ * nr₁ * nr₂)
    (hcross_im : -c₀ * ni₁ * ni₂ ≤ ci)
    {D : ℕ → ℝ}
    (hliminf : ∀ δ > 0, ∀ᶠ j in atTop,
      κ_p * (α₁ - (nr₁ ^ 2 + ni₁ ^ 2)) + κ_r * (α₂ - (nr₂ ^ 2 + ni₂ ^ 2)) +
        (HlsLean.Stability.dq p * nr₁ ^ 2 + HlsLean.Stability.dq r * nr₂ ^ 2 -
          (4 / (p * r)) * cr) +
        ((ni₁ ^ 2 + ni₂ ^ 2) / 2 + ci) - δ ≤ D j) :
    ∀ δ > 0, ∀ᶠ j in atTop,
      min (min κ_p κ_r)
        (min (HlsLean.Stability.lowerRoot (HlsLean.Stability.dq p) (HlsLean.Stability.dq r)
          (2 * σ / (p * r))) ((1 - c₀) / 2)) - δ ≤ D j := by
  intro δ hδ
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  filter_upwards [hliminf δ hδ] with j hj
  have hopt := (HlsLean.Stability.local_constant κ_p κ_r (HlsLean.Stability.dq p)
    (HlsLean.Stability.dq r) (2 * σ / (p * r)) c₀ hc₀).1
    (α₁ - (nr₁ ^ 2 + ni₁ ^ 2)) (α₂ - (nr₂ ^ 2 + ni₂ ^ 2)) nr₁ nr₂ ni₁ (-ni₂)
    (sub_nonneg.mpr hlost₁) (sub_nonneg.mpr hlost₂)
  have hunit : (α₁ - (nr₁ ^ 2 + ni₁ ^ 2)) + (α₂ - (nr₂ ^ 2 + ni₂ ^ 2)) +
      nr₁ ^ 2 + nr₂ ^ 2 + ni₁ ^ 2 + (-ni₂) ^ 2 = 1 := by linarith
  rw [hunit, mul_one] at hopt
  unfold HlsLean.Stability.block at hopt
  have hcr : (4 / (p * r)) * cr ≤ 2 * (2 * σ / (p * r)) * nr₁ * nr₂ := by
    have h4 : (0 : ℝ) ≤ 4 / (p * r) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcross_re h4
    linarith [show 4 / (p * r) * (σ * nr₁ * nr₂) = 2 * (2 * σ / (p * r)) * nr₁ * nr₂ by ring]
  linarith

/-- **Quantitative `L^2` Phase Alignment (`tao_clarity_2` §6.2):**
Given unit-modulus measurable phase functions `u, v : X → ℂ` on a probability coupling `(X, μ)`
whose centered correlation obeys the spectral contraction bound `c₀ ∈ [0, 1)`,
there exists a single constant unit phase `ω ∈ S¹` such that
`∫ ‖u - ω‖² + ∫ ‖v - ω‖² ≤ (2 / (1 - c₀)) * ∫ ‖u - v‖²`,
directly discharging the `L^2` bridge into `HlsLean.Stability.phase_alignment`. -/
theorem phase_alignment_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {c₀ : ℝ} (hc₀ : c₀ ∈ Ico (0 : ℝ) 1)
    {u v : X → ℂ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_unit : ∀ x, ‖u x‖ = 1) (hv_unit : ∀ x, ‖v x‖ = 1)
    (hcontract :
      (∫ x, (u x - ∫ t, u t ∂μ) * star (v x - ∫ t, v t ∂μ) ∂μ).re ≤
        c₀ * Real.sqrt ((∫ x, ‖u x - ∫ t, u t ∂μ‖ ^ 2 ∂μ) *
                        (∫ x, ‖v x - ∫ t, v t ∂μ‖ ^ 2 ∂μ))) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (∫ x, ‖u x - ω‖ ^ 2 ∂μ) + (∫ x, ‖v x - ω‖ ^ 2 ∂μ) ≤
        2 / (1 - c₀) * ∫ x, ‖u x - v x‖ ^ 2 ∂μ := by
  have hnorm_sub_c : ∀ x y : ℂ, ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * star y).re := fun x y => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm_add_c : ∀ x y : ℂ, ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * star y).re := fun x y => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hint_re_mul : ∀ {f : X → ℂ}, Integrable f μ → ∀ c : ℂ,
      (∫ x, (f x * c).re ∂μ) = ((∫ x, f x ∂μ) * c).re := fun {f} hf c => by
    have h1 := Complex.reCLM.integral_comp_comm (hf.mul_const c)
    rw [integral_mul_const] at h1
    exact h1
  have hu_int : Integrable u μ := Integrable.of_bound hu_meas 1 (Filter.Eventually.of_forall fun x => (hu_unit x).le)
  have hv_int : Integrable v μ := Integrable.of_bound hv_meas 1 (Filter.Eventually.of_forall fun x => (hv_unit x).le)
  let aVec : ℂ := ∫ t, u t ∂μ
  let bVec : ℂ := ∫ t, v t ∂μ
  let a : ℝ := ‖aVec‖
  let b : ℝ := ‖bVec‖
  let z : ℝ := (aVec * star bVec).re
  let s : ℝ := ‖aVec + bVec‖
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    calc ‖∫ t, u t ∂μ‖ ≤ ∫ t, ‖u t‖ ∂μ := norm_integral_le_integral_norm u
      _ = ∫ _, (1 : ℝ) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hu_unit)
      _ = 1 := by simp
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := by
    refine ⟨norm_nonneg _, ?_⟩
    calc ‖∫ t, v t ∂μ‖ ≤ ∫ t, ‖v t‖ ∂μ := norm_integral_le_integral_norm v
      _ = ∫ _, (1 : ℝ) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hv_unit)
      _ = 1 := by simp
  have hz_le : z ≤ a * b := by
    dsimp [z, a, b]
    calc (aVec * star bVec).re ≤ ‖aVec * star bVec‖ := Complex.re_le_norm _
      _ = ‖aVec‖ * ‖bVec‖ := by rw [norm_mul, norm_star]
  have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 + 2 * z := hnorm_add_c aVec bVec
  have hmul_star_self : ∀ w : ℂ, (w * star w).re = ‖w‖ ^ 2 := fun w => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hvar_u : (∫ x, ‖u x - aVec‖ ^ 2 ∂μ) = 1 - a ^ 2 := by
    have hpt : ∀ x, ‖u x - aVec‖ ^ 2 = (1 + a ^ 2) - 2 * (u x * star aVec).re := fun x => by
      rw [hnorm_sub_c, hu_unit x, one_pow]
    simp_rw [hpt]
    have hint_re : Integrable (fun x => 2 * (u x * star aVec).re) μ :=
      (Complex.reCLM.integrable_comp (hu_int.mul_const (star aVec))).const_mul 2
    rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ,
      one_smul, integral_const_mul, hint_re_mul hu_int (star aVec)]
    change 1 + a ^ 2 - 2 * (aVec * star aVec).re = 1 - a ^ 2
    rw [hmul_star_self]; dsimp [a]; ring
  have hvar_v : (∫ x, ‖v x - bVec‖ ^ 2 ∂μ) = 1 - b ^ 2 := by
    have hpt : ∀ x, ‖v x - bVec‖ ^ 2 = (1 + b ^ 2) - 2 * (v x * star bVec).re := fun x => by
      rw [hnorm_sub_c, hv_unit x, one_pow]
    simp_rw [hpt]
    have hint_re : Integrable (fun x => 2 * (v x * star bVec).re) μ :=
      (Complex.reCLM.integrable_comp (hv_int.mul_const (star bVec))).const_mul 2
    rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ,
      one_smul, integral_const_mul, hint_re_mul hv_int (star bVec)]
    change 1 + b ^ 2 - 2 * (bVec * star bVec).re = 1 - b ^ 2
    rw [hmul_star_self]; dsimp [b]; ring
  let T : ℝ := (1 / 2 : ℝ) * ∫ x, ‖u x - v x‖ ^ 2 ∂μ
  have hT_ge : 1 - z - c₀ * Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) ≤ T := by
    have huv_int : Integrable (fun x => u x * star (v x)) μ :=
      Integrable.of_bound (hu_meas.mul hv_meas.star) 1 (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_star, hu_unit x, hv_unit x, mul_one])
    have hv_star_int : Integrable (fun x => star (v x)) μ :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hv_int
    have hT_eq : T = 1 - (∫ x, u x * star (v x) ∂μ).re := by
      dsimp [T]
      have hpt : ∀ x, ‖u x - v x‖ ^ 2 = 2 - 2 * (u x * star (v x)).re := fun x => by
        rw [hnorm_sub_c, hu_unit x, hv_unit x]; norm_num
      simp_rw [hpt]
      have hint_re : Integrable (fun x => 2 * (u x * star (v x)).re) μ :=
        (Complex.reCLM.integrable_comp huv_int).const_mul 2
      rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ,
        one_smul, integral_const_mul]
      have hre : (∫ x, (u x * star (v x)).re ∂μ) = (∫ x, u x * star (v x) ∂μ).re :=
        Complex.reCLM.integral_comp_comm huv_int
      rw [hre]
      simp only [Complex.star_def]
      ring
    have hsplit : (∫ x, (u x - aVec) * star (v x - bVec) ∂μ) =
        (∫ x, u x * star (v x) ∂μ) - aVec * star bVec := by
      have hpt : (fun x => (u x - aVec) * star (v x - bVec)) =
          fun x => ((u x * star (v x) - u x * star bVec) - aVec * star (v x)) + aVec * star bVec := by
        funext x; simp [star_sub]; ring
      have h12 : Integrable (fun x => u x * star (v x) - u x * star bVec) μ :=
        huv_int.sub (hu_int.mul_const _)
      have h123 : Integrable (fun x => (u x * star (v x) - u x * star bVec) - aVec * star (v x)) μ :=
        h12.sub (hv_star_int.const_mul _)
      rw [hpt, integral_add h123 (integrable_const _), integral_sub h12 (hv_star_int.const_mul _),
        integral_sub huv_int (hu_int.mul_const _),
        integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
      have hstar_v : (∫ x, star (v x) ∂μ) = star bVec := by
        simpa [Complex.star_def] using Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hv_int
      rw [hstar_v]
      change (∫ x, u x * star (v x) ∂μ) - aVec * star bVec - aVec * star bVec + aVec * star bVec = _
      ring
    rw [hT_eq]
    have hre_split : (∫ x, (u x - aVec) * star (v x - bVec) ∂μ).re =
        (∫ x, u x * star (v x) ∂μ).re - z := by
      rw [hsplit, Complex.sub_re]
    rw [hvar_u, hvar_v] at hcontract
    linarith
  have halign := HlsLean.Stability.phase_alignment ha_mem hb_mem hz_le (norm_nonneg _) hs_sq hc₀ hT_ge
  let ω : ℂ := if s = 0 then 1 else ((s⁻¹ : ℝ) : ℂ) * (aVec + bVec)
  have hω_unit : ‖ω‖ = 1 := by
    dsimp [ω]
    split_ifs with hs0
    · exact norm_one
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0))]
      exact inv_mul_cancel₀ hs0
  have hω_dot : ((aVec + bVec) * star ω).re = s := by
    dsimp [ω]
    split_ifs with hs0
    · have hab0 : aVec + bVec = 0 := norm_eq_zero.mp hs0
      rw [hab0, hs0]; simp
    · rw [map_mul, Complex.conj_ofReal]
      have hmul : (aVec + bVec) * (starRingEnd ℂ) (aVec + bVec) = ((s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrearr : (aVec + bVec) * (((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (aVec + bVec)) =
          ((s⁻¹ : ℝ) : ℂ) * ((aVec + bVec) * (starRingEnd ℂ) (aVec + bVec)) := by ring
      rw [hrearr, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
  refine ⟨ω, hω_unit, ?_⟩
  have hsum_eq : (∫ x, ‖u x - ω‖ ^ 2 ∂μ) + (∫ x, ‖v x - ω‖ ^ 2 ∂μ) = 4 - 2 * s := by
    have h1 : (∫ x, ‖u x - ω‖ ^ 2 ∂μ) = 2 - 2 * (aVec * star ω).re := by
      have hpt : ∀ x, ‖u x - ω‖ ^ 2 = 2 - 2 * (u x * star ω).re := fun x => by
        rw [hnorm_sub_c, hu_unit x, hω_unit]; norm_num
      simp_rw [hpt]
      have hint_re : Integrable (fun x => 2 * (u x * star ω).re) μ :=
        (Complex.reCLM.integrable_comp (hu_int.mul_const (star ω))).const_mul 2
      rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ,
        one_smul, integral_const_mul, hint_re_mul hu_int (star ω)]
    have h2 : (∫ x, ‖v x - ω‖ ^ 2 ∂μ) = 2 - 2 * (bVec * star ω).re := by
      have hpt : ∀ x, ‖v x - ω‖ ^ 2 = 2 - 2 * (v x * star ω).re := fun x => by
        rw [hnorm_sub_c, hv_unit x, hω_unit]; norm_num
      simp_rw [hpt]
      have hint_re : Integrable (fun x => 2 * (v x * star ω).re) μ :=
        (Complex.reCLM.integrable_comp (hv_int.mul_const (star ω))).const_mul 2
      rw [integral_sub (integrable_const _) hint_re, integral_const, probReal_univ,
        one_smul, integral_const_mul, hint_re_mul hv_int (star ω)]
    rw [h1, h2, ← hω_dot, add_mul, Complex.add_re]
    ring
  rw [hsum_eq]
  refine halign.trans_eq ?_
  dsimp [T]; ring

/-- **Concentration Sharpness Recovery Limit (`tao_clarity_2` §6.1):**
For a concentrated spike taking value `u : ℂ` on a set of probability `e → 0⁺` and `1` elsewhere,
the normalized deficit `1 - (1 + e (Re u - 1)) / (1 + e (‖u‖^q - 1))^(1/q)` divided by `e`
converges to the exact pointwise Mazur cost `mazurCostC q u`. -/
theorem recovery_concentration_limit {q : ℝ} (hq : 1 < q) (u : ℂ) :
    Tendsto
      (fun e : ℝ => (1 - (1 + e * (u.re - 1)) * (1 + e * (‖u‖ ^ q - 1)) ^ (-(1 / q))) / e)
      (𝓝[>] (0 : ℝ)) (𝓝 (mazurCostC q u)) := by
  have hq0 : 0 < q := by linarith
  let g : ℝ → ℝ := fun e => (1 + e * (u.re - 1)) * (1 + e * (‖u‖ ^ q - 1)) ^ (-(1 / q))
  have hlin1 : HasDerivAt (fun e : ℝ => 1 + e * (u.re - 1)) (u.re - 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.re - 1)).const_add 1
  have hlin2 : HasDerivAt (fun e : ℝ => 1 + e * (‖u‖ ^ q - 1)) (‖u‖ ^ q - 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (‖u‖ ^ q - 1)).const_add 1
  have hpow : HasDerivAt (fun e : ℝ => (1 + e * (‖u‖ ^ q - 1)) ^ (-(1 / q)))
      ((‖u‖ ^ q - 1) * (-(1 / q)) * (1 + (0 : ℝ) * (‖u‖ ^ q - 1)) ^ (-(1 / q) - 1)) 0 := by
    have hpos : (1 : ℝ) + (0 : ℝ) * (‖u‖ ^ q - 1) ≠ 0 := by norm_num
    exact hlin2.rpow_const (Or.inl hpos)
  have hmul : HasDerivAt g
      ((u.re - 1) * (1 + (0 : ℝ) * (‖u‖ ^ q - 1)) ^ (-(1 / q)) +
       (1 + (0 : ℝ) * (u.re - 1)) *
         ((‖u‖ ^ q - 1) * (-(1 / q)) * (1 + (0 : ℝ) * (‖u‖ ^ q - 1)) ^ (-(1 / q) - 1))) 0 :=
    hlin1.mul hpow
  have hderiv : HasDerivAt (fun e => 1 - g e) (mazurCostC q u) 0 := by
    have hneg := hmul.const_sub 1
    refine hneg.congr_deriv ?_
    simp only [zero_mul, add_zero, Real.one_rpow, mul_one, one_mul]
    unfold mazurCostC
    ring
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono 0 fun e (he : (0 : ℝ) < e) => ne_of_gt he)
  refine hsl.congr' (Filter.Eventually.of_forall fun e => ?_)
  simp only [slope_def_field, g, zero_mul, add_zero, Real.one_rpow, mul_one, sub_self, sub_zero]

/-- **Sharpness Ratio Limit (`tao_clarity_2` §6.1):**
For any spike `u ≠ 1`, the ratio of the spike deficit to the squared Mazur displacement
`e * ‖M_q(u) - 1‖²` converges to `mazurCostC q u / ‖M_q(u) - 1‖²`, recovering `κ(q)` (for `u ≥ 0`)
and `κ_signed(q)` (for general `u : ℂ`) as exact local concentration constants. -/
theorem recovery_concentration_ratio_limit {q : ℝ} (hq : 1 < q) {u : ℂ}
    (hu : HlsLean.Stability.mazur q u ≠ 1) :
    0 < ‖HlsLean.Stability.mazur q u - 1‖ ^ 2 ∧
    Tendsto
      (fun e : ℝ =>
        (1 - (1 + e * (u.re - 1)) * (1 + e * (‖u‖ ^ q - 1)) ^ (-(1 / q))) /
          (e * ‖HlsLean.Stability.mazur q u - 1‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (mazurCostC q u / ‖HlsLean.Stability.mazur q u - 1‖ ^ 2)) := by
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu)), ?_⟩
  have hlim := (recovery_concentration_limit hq u).div_const (‖HlsLean.Stability.mazur q u - 1‖ ^ 2)
  refine hlim.congr fun e => ?_
  rw [div_div]

/-- **Quantitative `L^2` Phase Alignment with Amplitude Perturbation (`tao_clarity_2` §6.2):**
Combines `phase_alignment_L2` with `HlsLean.Stability.phase_quantitative` to bound the full
aligned displacement `d` in terms of the amplitude error `e` and total deficit `D`. -/
theorem phase_quantitative_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {c₀ D d e C : ℝ} (hc₀ : c₀ ∈ Ico (0 : ℝ) 1)
    {u v : X → ℂ} (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu_unit : ∀ x, ‖u x‖ = 1) (hv_unit : ∀ x, ‖v x‖ = 1)
    (hcontract :
      (∫ x, (u x - ∫ t, u t ∂μ) * star (v x - ∫ t, v t ∂μ) ∂μ).re ≤
        c₀ * Real.sqrt ((∫ x, ‖u x - ∫ t, u t ∂μ‖ ^ 2 ∂μ) *
                        (∫ x, ‖v x - ∫ t, v t ∂μ‖ ^ 2 ∂μ)))
    (hT_bd : (1 / 2 : ℝ) * (∫ x, ‖u x - v x‖ ^ 2 ∂μ) ≤ 4 * D + 2 * C * e)
    (hd_bd : ∀ ω : ℂ, ‖ω‖ = 1 →
      d ≤ 2 * e + 2 * ((∫ x, ‖u x - ω‖ ^ 2 ∂μ) + (∫ x, ‖v x - ω‖ ^ 2 ∂μ))) :
    d ≤ 2 * e + (32 * D + 16 * C * e) / (1 - c₀) := by
  obtain ⟨ω, hω_unit, hω_le⟩ := phase_alignment_L2 hc₀ hu_meas hv_meas hu_unit hv_unit hcontract
  let T : ℝ := (1 / 2 : ℝ) * ∫ x, ‖u x - v x‖ ^ 2 ∂μ
  let s : ℝ := 2 - ((∫ x, ‖u x - ω‖ ^ 2 ∂μ) + (∫ x, ‖v x - ω‖ ^ 2 ∂μ)) / 2
  have h4s : 4 - 2 * s = (∫ x, ‖u x - ω‖ ^ 2 ∂μ) + (∫ x, ‖v x - ω‖ ^ 2 ∂μ) := by dsimp [s]; ring
  have h1 : 4 - 2 * s ≤ 4 * T / (1 - c₀) := by
    rw [h4s]
    refine hω_le.trans_eq ?_
    dsimp [T]; ring
  exact HlsLean.Stability.phase_quantitative hc₀.2 h1 hT_bd (h4s ▸ hd_bd ω hω_unit)

end RelaxedSecondVariation

/-! ## Section 4: Uniform Convexity Extraction & Global Bianchi–Egnell Transfer (Theorem 4) -/

section GlobalBianchiEgnellAndClarkson

/-! ### 4.1 Uniform Convexity Strong Convergence Extraction via `Scout4.Clarkson` -/

/-- In any uniformly convex real normed space, two sequences in the closed unit ball whose sum
approaches norm `2` must have their difference converge to `0` in norm. -/
theorem uniformConvex_norm_sub_tendsto_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {x y : ℕ → X}
    (hx : ∀ j, ‖x j‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hsum : Tendsto (fun j => ‖x j + y j‖) atTop (𝓝 2)) :
    Tendsto (fun j => ‖x j - y j‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub X hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsum.eventually (lt_mem_nhds (sub_lt_self (2 : ℝ) hδ)))
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra! hge
  exact (hN j hj).not_ge (huc (hx j) (hy j) hge)

/-- **`L^p` Uniform Convexity Extraction (`1 < p < ∞`, real exponent):**
Direct application of `Scout4.Clarkson.uniformConvexSpace_ofReal`: for unit-ball sequences
`f_j, g_j ∈ L^p(μ; E)` with `‖f_j + g_j‖_p → 2`, we have strong convergence `‖f_j - g_j‖_p → 0`. -/
theorem lp_norm_sub_tendsto_zero_of_add_tendsto_two {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpaceable E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f g : ℕ → Lp E (ENNReal.ofReal p) μ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1)
    (hsum : Tendsto (fun j => ‖f j + g j‖) atTop (𝓝 2)) :
    Tendsto (fun j => ‖f j - g j‖) atTop (𝓝 0) :=
  @uniformConvex_norm_sub_tendsto_zero _ _ _ (Scout4.Clarkson.uniformConvexSpace_ofReal hp) f g
    hf hg hsum

/-- **`L^p` Uniform Convexity Extraction (`1 < p < ∞`, `ℝ≥0∞` exponent):** -/
theorem lp_norm_sub_tendsto_zero_of_add_tendsto_two_ennreal {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpaceable E]
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ⊤)
    {f g : ℕ → Lp E p μ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1)
    (hsum : Tendsto (fun j => ‖f j + g j‖) atTop (𝓝 2)) :
    Tendsto (fun j => ‖f j - g j‖) atTop (𝓝 0) :=
  @uniformConvex_norm_sub_tendsto_zero _ _ _ (Scout4.Clarkson.uniformConvexSpace hp ht) f g
    hf hg hsum

/-- Exact identity between the `Lp` norm and the Bochner `p`-th root integral for `0 < p < ∞`. -/
theorem lp_norm_eq_rpow_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    ‖u‖ = (∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow := Scout4.Kernel.eLpNorm_rpow_eq (Lp.aestronglyMeasurable u) hp0 hptop
  rw [ENNReal.toReal_ofReal hp.le] at hpow
  have hint : Integrable (fun x => ‖u x‖ ^ p) μ := HlsLean.Stability.moment_int hp (Lp.memLp u)
  have hlint : (∫⁻ x, ‖u x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, ‖u x‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  rw [hlint] at hpow
  have hnn : 0 ≤ ∫ x, ‖u x‖ ^ p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have heLp_eq : eLpNorm u (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, ‖u x‖ ^ p ∂μ) ^ (1 / p)) := by
    have h1 := congrArg (fun z : ENNReal => z ^ (1 / p)) hpow
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1
    exact h1.trans (ENNReal.ofReal_rpow_of_nonneg hnn (div_nonneg zero_le_one hp.le))
  rw [Lp.norm_def, heLp_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]

/-- **Dual-Pairing Strong Convergence in `L^p(μ)`:**
If unit-ball sequences `f_j, g_j ∈ L^p(μ)` and dual test functions `v_j ∈ L^q(μ)` (`1/p + 1/q = 1`)
satisfy `∫ (f_j + g_j) * v_j → 2`, then Hölder forces `‖f_j + g_j‖_p → 2` and uniform convexity
(`Scout4.Clarkson.uniformConvexSpace_ofReal`) yields strong convergence `‖f_j - g_j‖_p → 0`. -/
theorem lp_dual_pairing_strong_conv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hp : 1 < p) (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f g : ℕ → Lp ℝ (ENNReal.ofReal p) μ} {v : ℕ → Lp ℝ (ENNReal.ofReal q) μ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hg : ∀ j, ‖g j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1)
    (hpair : Tendsto (fun j => ∫ x, ((f j : α → ℝ) x + (g j : α → ℝ) x) * (v j : α → ℝ) x ∂μ)
      atTop (𝓝 2)) :
    Tendsto (fun j => ‖f j - g j‖) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : Tendsto (fun j => ‖f j + g j‖) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpair tendsto_const_nhds (fun j => ?_) (fun j => ?_)
    · let fg : Lp ℝ (ENNReal.ofReal p) μ := f j + g j
      have hae : (fun x => ((f j : α → ℝ) x + (g j : α → ℝ) x) * (v j : α → ℝ) x) =ᵐ[μ]
          (fun x => (fg : α → ℝ) x * (v j : α → ℝ) x) := by
        filter_upwards [Lp.coeFn_add (f j) (g j)] with x hx
        rw [show (fg : α → ℝ) x = (f j : α → ℝ) x + (g j : α → ℝ) x from hx]
      rw [integral_congr_ae hae]
      have h1 : (∫ x, (fg : α → ℝ) x * (v j : α → ℝ) x ∂μ) ≤
          ∫ x, |(fg : α → ℝ) x| * |(v j : α → ℝ) x| ∂μ := by
        calc (∫ x, (fg : α → ℝ) x * (v j : α → ℝ) x ∂μ)
            ≤ |∫ x, (fg : α → ℝ) x * (v j : α → ℝ) x ∂μ| := le_abs_self _
          _ ≤ ∫ x, |(fg : α → ℝ) x * (v j : α → ℝ) x| ∂μ := abs_integral_le_integral_abs
          _ = ∫ x, |(fg : α → ℝ) x| * |(v j : α → ℝ) x| ∂μ := by simp_rw [abs_mul]
      have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (Lp.memLp fg).norm)
        (by simpa [Real.norm_eq_abs] using (Lp.memLp (v j)).norm)
      have hnorm_fg : (∫ x, |(fg : α → ℝ) x| ^ p ∂μ) ^ (1 / p) = ‖fg‖ := by
        simpa [Real.norm_eq_abs] using (lp_norm_eq_rpow_integral hp0 fg).symm
      have hnorm_v : (∫ x, |(v j : α → ℝ) x| ^ q ∂μ) ^ (1 / q) = ‖v j‖ := by
        simpa [Real.norm_eq_abs] using (lp_norm_eq_rpow_integral hq0 (v j)).symm
      rw [hnorm_fg, hnorm_v] at h2
      calc (∫ x, (fg : α → ℝ) x * (v j : α → ℝ) x ∂μ)
          ≤ ‖fg‖ * ‖v j‖ := h1.trans h2
        _ ≤ ‖fg‖ * 1 := mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
        _ = ‖fg‖ := mul_one _
    · calc ‖f j + g j‖ ≤ ‖f j‖ + ‖g j‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hf j) (hg j)
        _ = 2 := by norm_num
  exact lp_norm_sub_tendsto_zero_of_add_tendsto_two hp hf hg hsum

/-! ### 4.2 Brézis–Lieb & Lions Two-Slot No-Splitting Strict Convexity -/

/-- **Brézis–Lieb No-Splitting Lemma (1-Slot):**
For `q > 1` and `a ∈ (0, 1]`, if `1 ≤ a^q + (1 - a)^q`, then `a = 1`. -/
theorem brezis_lieb_no_splitting {a q : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hq : 1 < q)
    (hsplit : 1 ≤ a ^ q + (1 - a) ^ q) : a = 1 := by
  by_contra hne
  have ha_lt : a < 1 := lt_of_le_of_ne ha1 hne
  have h1a0 : 0 < 1 - a := sub_pos.mpr ha_lt
  have h1a1 : 1 - a < 1 := by linarith
  have h1 : a ^ q < a := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ha0 ha_lt hq
  have h2 : (1 - a) ^ q < 1 - a := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h1a0 h1a1 hq
  linarith

/-- **Brézis–Lieb Dichotomy (1-Slot):**
For `q > 1` and `a ∈ [0, 1]`, `1 ≤ a^q + (1 - a)^q` forces `a = 0 ∨ a = 1`. -/
theorem brezis_lieb_dichotomy {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq : 1 < q)
    (hsplit : 1 ≤ a ^ q + (1 - a) ^ q) : a = 0 ∨ a = 1 := by
  rcases ha0.eq_or_lt with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr (brezis_lieb_no_splitting hpos ha1 hq hsplit)

/-- **Lions–Lieb Two-Slot No-Splitting Lemma (Critical HLS & Stein–Weiss):**
Whenever `p > 1`, `r > 1`, and `1/p + 1/r > 1`, no nontrivial splitting of two unit-mass
profiles `(a, b) ∈ [0, 1]²` can saturate the super-additive energy bound
`1 ≤ a^(1/p) b^(1/r) + (1 - a)^(1/p) (1 - b)^(1/r)`: necessarily `(a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)`. -/
theorem lions_two_slot_no_splitting {p r a b : ℝ} (hp : 1 < p) (hr : 1 < r)
    (hsuper : 1 < 1 / p + 1 / r) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hsplit : 1 ≤ a ^ (1 / p) * b ^ (1 / r) + (1 - a) ^ (1 / p) * (1 - b) ^ (1 / r)) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  let s : ℝ := 1 / p + 1 / r
  let w₁ : ℝ := (1 / p) / s
  let w₂ : ℝ := (1 / r) / s
  have hs : 1 < s := hsuper
  have hs0 : 0 < s := by linarith
  have hw₁ : 0 < w₁ := div_pos (by positivity) hs0
  have hw₂ : 0 < w₂ := div_pos (by positivity) hs0
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂, s]; field_simp
  have ham1 : a ^ (1 / p) * b ^ (1 / r) ≤ w₁ * a ^ s + w₂ * b ^ s := by
    have h := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (Real.rpow_nonneg ha.1 s) (Real.rpow_nonneg hb.1 s) hw_sum
    rw [← Real.rpow_mul ha.1, ← Real.rpow_mul hb.1] at h
    have hsw1 : s * w₁ = 1 / p := by dsimp [w₁]; field_simp
    have hsw2 : s * w₂ = 1 / r := by dsimp [w₂]; field_simp
    rwa [hsw1, hsw2] at h
  have ham2 : (1 - a) ^ (1 / p) * (1 - b) ^ (1 / r) ≤ w₁ * (1 - a) ^ s + w₂ * (1 - b) ^ s := by
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
    have h := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
      (Real.rpow_nonneg h1a s) (Real.rpow_nonneg h1b s) hw_sum
    rw [← Real.rpow_mul h1a, ← Real.rpow_mul h1b] at h
    have hsw1 : s * w₁ = 1 / p := by dsimp [w₁]; field_simp
    have hsw2 : s * w₂ = 1 / r := by dsimp [w₂]; field_simp
    rwa [hsw1, hsw2] at h
  have ha_le : a ^ s + (1 - a) ^ s ≤ 1 := by
    have h1 : a ^ s ≤ a := by
      rcases ha.1.eq_or_lt with rfl | hpos
      · rw [Real.zero_rpow hs0.ne']
      · exact Real.rpow_le_self_of_le_one ha.1 ha.2 hs.le
    have h2 : (1 - a) ^ s ≤ 1 - a :=
      Real.rpow_le_self_of_le_one (sub_nonneg.mpr ha.2) (by linarith [ha.1]) hs.le
    linarith
  have hb_le : b ^ s + (1 - b) ^ s ≤ 1 := by
    have h1 : b ^ s ≤ b := Real.rpow_le_self_of_le_one hb.1 hb.2 hs.le
    have h2 : (1 - b) ^ s ≤ 1 - b :=
      Real.rpow_le_self_of_le_one (sub_nonneg.mpr hb.2) (by linarith [hb.1]) hs.le
    linarith
  have hcomb : 1 ≤ w₁ * (a ^ s + (1 - a) ^ s) + w₂ * (b ^ s + (1 - b) ^ s) := by linarith
  have ha_eq : 1 ≤ a ^ s + (1 - a) ^ s := by
    by_contra! hlt
    have h1 := mul_lt_mul_of_pos_left hlt hw₁
    have h2 := mul_le_mul_of_nonneg_left hb_le hw₂.le
    linarith
  have hb_eq : 1 ≤ b ^ s + (1 - b) ^ s := by
    by_contra! hlt
    have h1 := mul_le_mul_of_nonneg_left ha_le hw₁.le
    have h2 := mul_lt_mul_of_pos_left hlt hw₂
    linarith
  rcases brezis_lieb_dichotomy ha.1 ha.2 hs ha_eq with rfl | rfl <;>
    rcases brezis_lieb_dichotomy hb.1 hb.2 hs hb_eq with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exfalso
    simp only [sub_zero, sub_self, Real.zero_rpow (div_pos one_pos hp0).ne',
      Real.zero_rpow (div_pos one_pos hr0).ne', Real.one_rpow, zero_mul, mul_zero, add_zero] at hsplit
    linarith
  · exfalso
    simp only [sub_zero, sub_self, Real.zero_rpow (div_pos one_pos hp0).ne',
      Real.zero_rpow (div_pos one_pos hr0).ne', Real.one_rpow, zero_mul, mul_zero, add_zero] at hsplit
    linarith
  · exact Or.inr ⟨rfl, rfl⟩

/-! ### 4.3 Abstract Compactness-Modulo-Symmetries → Global Bianchi–Egnell Transfer -/

/-- **Abstract Compactness-Modulo-Symmetries to Global Bianchi–Egnell Transfer:**
If a nonnegative symmetry-invariant deficit `D` is lower semicontinuous, a bounded nonnegative
symmetry-invariant squared distance `R ≤ B` is continuous with `D x = 0 → R x = 0`, minimizing
sequences are precompact modulo symmetries, and `D` obeys local coercivity `c_loc * R ≤ D` on
`R ≤ r`, then:
1. Every minimizing sequence has a subsequence with `R → 0`;
2. `Scout4.Stability.global_of_bounded_sqDist` yields a global constant `0 < C ≤ c_loc` with
   `C * R x ≤ D x` for all `x`;
3. There exists a uniform gap `ε > 0` such that `D x < ε → R x ≤ r` (the exact qualitative
   input to `HlsLean.Global.global_mazur_bounds`). -/
theorem bianchi_egnell_compactness_transfer {X G : Type*} [TopologicalSpace X]
    {act : G → X → X} {D R : X → ℝ} {B r c_loc : ℝ}
    (hD_nn : ∀ x, 0 ≤ D x) (hD_inv : ∀ g x, D (act g x) = D x)
    (hD_lsc : LowerSemicontinuous D)
    (hR_nn : ∀ x, 0 ≤ R x) (hB : 0 < B) (hR_le : ∀ x, R x ≤ B)
    (hR_inv : ∀ g x, R (act g x) = R x) (hR_cont : Continuous R)
    (hchar : ∀ x, D x = 0 → R x = 0)
    (hcomp : ∀ u : ℕ → X, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ (g : ℕ → G) (φ : ℕ → ℕ) (x₀ : X), StrictMono φ ∧
        Tendsto (fun n => act (g n) (u (φ n))) atTop (𝓝 x₀))
    (hr : 0 < r) (hc : 0 < c_loc) (hloc : ∀ x, R x ≤ r → c_loc * R x ≤ D x) :
    (∀ u : ℕ → X, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (R ∘ u ∘ φ) atTop (𝓝 0)) ∧
    (∃ C : ℝ, 0 < C ∧ C ≤ c_loc ∧ ∀ x, C * R x ≤ D x) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ x, D x < ε → R x ≤ r) := by
  have hseq : ∀ u : ℕ → X, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (R ∘ u ∘ φ) atTop (𝓝 0) := by
    intro u hu
    obtain ⟨g, φ, x₀, hφ, hlim⟩ := hcomp u hu
    have hDv : Tendsto (fun n => D (act (g n) (u (φ n)))) atTop (𝓝 0) := by
      have hsub : Tendsto (D ∘ u ∘ φ) atTop (𝓝 0) := hu.comp hφ.tendsto_atTop
      exact hsub.congr fun n => (hD_inv (g n) (u (φ n))).symm
    have hDx0 : D x₀ = 0 := by
      refine le_antisymm ?_ (hD_nn x₀)
      by_contra! hpos
      have hev1 : ∀ᶠ n in atTop, D x₀ / 2 < D (act (g n) (u (φ n))) :=
        hlim.eventually (hD_lsc x₀ (D x₀ / 2) (half_lt_self hpos))
      have hev2 : ∀ᶠ n in atTop, D (act (g n) (u (φ n))) < D x₀ / 2 :=
        hDv.eventually (gt_mem_nhds (half_pos hpos))
      obtain ⟨n, h1, h2⟩ := (hev1.and hev2).exists
      exact (h1.trans h2).false
    have hRx0 : R x₀ = 0 := hchar x₀ hDx0
    have hRv : Tendsto (fun n => R (act (g n) (u (φ n)))) atTop (𝓝 0) := by
      simpa [hRx0, Function.comp_def] using (hR_cont.tendsto x₀).comp hlim
    refine ⟨φ, hφ, hRv.congr fun n => ?_⟩
    exact hR_inv (g n) (u (φ n))
  obtain ⟨C, hC_pos, hC_le, hC_glob⟩ :=
    Scout4.Stability.global_of_bounded_sqDist hD_nn hR_nn hB hR_le hr hc hloc hseq
  refine ⟨hseq, ⟨C, hC_pos, hC_le, hC_glob⟩, ⟨C * r, mul_pos hC_pos hr, fun x hx => ?_⟩⟩
  by_contra! hgt
  have h1 : C * r < C * R x := mul_lt_mul_of_pos_left hgt hC_pos
  linarith [hC_glob x]

/-- **Optimal Global Bianchi–Egnell Constant Characterization (`c_BE ≤ c_loc`):**
Given global coercivity `C * R ≤ D` with `C > 0` and at least one non-extremizer (`0 < R x`),
the optimal global constant `c_BE = inf { D x / R x | 0 < R x }` is strictly positive,
is the greatest global constant, and is bounded above by every local infimum on `{0 < R x ≤ r'}`. -/
theorem bianchi_egnell_optimal_constant {X : Type*} {D R : X → ℝ} {C : ℝ}
    (hD_nn : ∀ x, 0 ≤ D x) (hR_nn : ∀ x, 0 ≤ R x)
    (hC : 0 < C) (hglob : ∀ x, C * R x ≤ D x)
    (hne : ∃ x, 0 < R x) :
    let c_BE := sInf ((fun x => D x / R x) '' {x | 0 < R x})
    0 < c_BE ∧
    IsGreatest {c : ℝ | ∀ x, c * R x ≤ D x} c_BE ∧
    (∀ r' : ℝ, (∃ x, 0 < R x ∧ R x ≤ r') →
      c_BE ≤ sInf ((fun x => D x / R x) '' {x | 0 < R x ∧ R x ≤ r'})) := by
  intro c_BE
  have hS_ne : ((fun x => D x / R x) '' {x | 0 < R x}).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨D x / R x, mem_image_of_mem _ hx⟩
  have hS_bdd : BddBelow ((fun x => D x / R x) '' {x | 0 < R x}) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ hx).mpr (hglob x)
  have hC_le : C ≤ c_BE := le_csInf hS_ne fun y hy => by
    rcases hy with ⟨x, hx, rfl⟩
    exact (le_div_iff₀ hx).mpr (hglob x)
  refine ⟨hC.trans_le hC_le, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rcases (hR_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hD_nn x
    · exact (le_div_iff₀ hpos).mp (csInf_le hS_bdd (mem_image_of_mem _ hpos))
  · intro c hc
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ hx).mpr (hc x)
  · intro r' hne_loc
    obtain ⟨x, hx1, hx2⟩ := hne_loc
    refine csInf_le_csInf hS_bdd ⟨D x / R x, mem_image_of_mem _ ⟨hx1, hx2⟩⟩ ?_
    exact Set.image_mono fun y hy => hy.1

/-! ### 4.4 Unit-Sphere Mazur Distance Bound (`B = 8`) & Full Theorem 4 Assembly -/

/-- Nonnegativity of the squared Mazur distance `mazurDistSq`. -/
theorem mazurDistSq_nonneg {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {p : ℝ} (f g : X → E) :
    0 ≤ HlsLean.Stability.mazurDistSq μ p f g :=
  integral_nonneg fun _ => sq_nonneg _

/-- **Unit-Sphere Mazur Distance Upper Bound (`B = 4` per slot):**
For any two unit `L^p(μ; E)` functions `f, g`, `mazurDistSq μ p f g ≤ 4`. -/
theorem mazurDistSq_le_four {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {p : ℝ} (hp : 0 < p) {f g : X → E}
    (hf : HlsLean.Global.UnitLp μ p f) (hg : HlsLean.Global.UnitLp μ p g) :
    HlsLean.Stability.mazurDistSq μ p f g ≤ 4 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hmf : MemLp (fun x => HlsLean.Stability.mazur p (f x)) (ENNReal.ofReal 2) μ :=
    HlsLean.Stability.radial_mem hp h2 hf.1
  have hmg : MemLp (fun x => HlsLean.Stability.mazur p (g x)) (ENNReal.ofReal 2) μ :=
    HlsLean.Stability.radial_mem hp h2 hg.1
  have hdiff_int : Integrable (fun x => ‖HlsLean.Stability.mazur p (f x) -
      HlsLean.Stability.mazur p (g x)‖ ^ 2) μ := by
    have hsub := hmf.sub hmg
    simpa [Real.rpow_two] using HlsLean.Stability.moment_int h2 hsub
  have hf_int : Integrable (fun x => ‖f x‖ ^ p) μ := HlsLean.Stability.moment_int hp hf.1
  have hg_int : Integrable (fun x => ‖g x‖ ^ p) μ := HlsLean.Stability.moment_int hp hg.1
  have hrhs_int : Integrable (fun x => 2 * (‖f x‖ ^ p + ‖g x‖ ^ p)) μ :=
    (hf_int.add hg_int).const_mul 2
  have hpt : ∀ x, ‖HlsLean.Stability.mazur p (f x) - HlsLean.Stability.mazur p (g x)‖ ^ 2 ≤
      2 * (‖f x‖ ^ p + ‖g x‖ ^ p) := fun x => by
    have ha : ‖HlsLean.Stability.mazur p (f x)‖ ^ 2 = ‖f x‖ ^ p := by
      rw [HlsLean.Stability.mazur, HlsLean.Stability.norm_radial (div_pos hp h2),
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ two_ne_zero]
    have hb : ‖HlsLean.Stability.mazur p (g x)‖ ^ 2 = ‖g x‖ ^ p := by
      rw [HlsLean.Stability.mazur, HlsLean.Stability.norm_radial (div_pos hp h2),
        ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ two_ne_zero]
    have htri : ‖HlsLean.Stability.mazur p (f x) - HlsLean.Stability.mazur p (g x)‖ ≤
        ‖HlsLean.Stability.mazur p (f x)‖ + ‖HlsLean.Stability.mazur p (g x)‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖HlsLean.Stability.mazur p (f x)‖ - ‖HlsLean.Stability.mazur p (g x)‖)]
  calc HlsLean.Stability.mazurDistSq μ p f g
      ≤ ∫ x, 2 * (‖f x‖ ^ p + ‖g x‖ ^ p) ∂μ := integral_mono hdiff_int hrhs_int hpt
    _ = 2 * ((∫ x, ‖f x‖ ^ p ∂μ) + (∫ x, ‖g x‖ ^ p ∂μ)) := by
        rw [integral_const_mul, integral_add hf_int hg_int]
    _ = 2 * (HlsLean.Stability.moment μ p f + HlsLean.Stability.moment μ p g) := rfl
    _ = 4 := by rw [hf.2, hg.2]; norm_num

/-- **Unit-Sphere Two-Slot Mazur Cost Upper Bound (`B = 8`):**
For any unit `L^p × L^r` pairs `(f, g)` and `z`, `0 ≤ mazurCost μ p r f g z ≤ 8`. -/
theorem mazurCost_mem_Icc_eight {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {f g : X → E} {z : (X → E) × (X → E)}
    (hf : HlsLean.Global.UnitLp μ p f) (hg : HlsLean.Global.UnitLp μ r g)
    (hz1 : HlsLean.Global.UnitLp μ p z.1) (hz2 : HlsLean.Global.UnitLp μ r z.2) :
    HlsLean.Global.mazurCost μ p r f g z ∈ Icc (0 : ℝ) 8 := by
  refine ⟨add_nonneg (mazurDistSq_nonneg _ _) (mazurDistSq_nonneg _ _), ?_⟩
  have h1 := mazurDistSq_le_four hp hf hz1
  have h2 := mazurDistSq_le_four hr hg hz2
  unfold HlsLean.Global.mazurCost
  linarith

/-- The infimum of `mazurCost` over any nonempty orbit `O` of unit `L^p × L^r` pairs lies in `[0, 8]`. -/
theorem inf_mazurCost_mem_Icc_eight {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {f g : X → E} {O : Set ((X → E) × (X → E))}
    (hf : HlsLean.Global.UnitLp μ p f) (hg : HlsLean.Global.UnitLp μ r g)
    (hOne : O.Nonempty) (hO : ∀ z ∈ O, HlsLean.Global.UnitLp μ p z.1 ∧ HlsLean.Global.UnitLp μ r z.2)
    {d₂ : ℝ} (hd₂ : IsGLB (HlsLean.Global.mazurCost μ p r f g '' O) d₂) :
    d₂ ∈ Icc (0 : ℝ) 8 := by
  constructor
  · apply hd₂.2
    rintro _ ⟨z, hz, rfl⟩
    exact (mazurCost_mem_Icc_eight hp hr hf hg (hO z hz).1 (hO z hz).2).1
  · obtain ⟨z₀, hz₀⟩ := hOne
    exact (hd₂.1 (mem_image_of_mem _ hz₀)).trans
      (mazurCost_mem_Icc_eight hp hr hf hg (hO z₀ hz₀).1 (hO z₀ hz₀).2).2

/-- **Full Theorem 4 Global Stability Assembly (`Scout4` + `Global` + `Stability`):**
Given a family of unit `L^p × L^r` pairs `(f i, g i)` with common nonempty orbit `O` of unit
extremizers, nonnegative deficit `D i ≤ 1`, Mazur-distance infimum `d₂ i`, and sharp-power
distance infimum `cost i`, local two-sided Mazur bounds on `d₂ ≤ r₀`, and qualitative
compactness of minimizing sequences (`D(u_n) → 0` admits a subsequence with `d₂(u_{φ n}) → 0`):
1. The squared Mazur distance is automatically bounded in `[0, 8]`;
2. Global two-sided Mazur stability holds (`0 < c ≤ C`, `c * d₂ i ≤ D i ≤ C * d₂ i`);
3. Global sharp-exponent `L^p × L^r` stability holds with explicit constant
   `c_Lp = c / max (comparison 2 p) (comparison 2 r)` and exponents `max 2 p`, `max 2 r`;
4. The exponents `max 2 p` and `max 2 r` are individually sharp (`HlsLean.Stability.optimal_exponent`). -/
theorem theorem4_global_stability_full {ι X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {p r r₀ k K : ℝ}
    (hp : 1 < p) (hr : 1 < r) (hr₀ : 0 < r₀) (hk : 0 < k)
    {f g : ι → X → E} {O : Set ((X → E) × (X → E))}
    (hOne : O.Nonempty) (hO : ∀ z ∈ O, HlsLean.Global.UnitLp μ p z.1 ∧ HlsLean.Global.UnitLp μ r z.2)
    (hf : ∀ i, HlsLean.Global.UnitLp μ p (f i)) (hg : ∀ i, HlsLean.Global.UnitLp μ r (g i))
    {D d₂ cost : ι → ℝ}
    (hD_nn : ∀ i, 0 ≤ D i) (hD_le : ∀ i, D i ≤ 1)
    (hd₂ : ∀ i, IsGLB (HlsLean.Global.mazurCost μ p r (f i) (g i) '' O) (d₂ i))
    (hcost : ∀ i, IsGLB (HlsLean.Global.powerCost μ p r (f i) (g i) '' O) (cost i))
    (hloc : ∀ i, d₂ i ≤ r₀ → k * d₂ i ≤ D i ∧ D i ≤ K * d₂ i)
    (hseq : ∀ u : ℕ → ι, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (d₂ ∘ u ∘ φ) atTop (𝓝 0)) :
    (∀ i, d₂ i ∈ Icc (0 : ℝ) 8) ∧
    (∃ c > 0, ∃ C ≥ c,
      (∀ i, c * d₂ i ≤ D i ∧ D i ≤ C * d₂ i) ∧
      0 < c / max (HlsLean.Stability.comparison 2 p) (HlsLean.Stability.comparison 2 r) ∧
      ∀ i, c / max (HlsLean.Stability.comparison 2 p) (HlsLean.Stability.comparison 2 r) * cost i ≤ D i) ∧
    (∀ e : ℝ, 0 < e → e < max 2 p → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ p + y ^ p + z ^ p = 1 ∧
        C' * (2 * (y ^ (p / 2) - z ^ (p / 2)) ^ 2) < ((2 * |y - z| ^ p) ^ (1 / p)) ^ e) ∧
    (∀ e : ℝ, 0 < e → e < max 2 r → ∀ C' > 0,
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ^ r + y ^ r + z ^ r = 1 ∧
        C' * (2 * (y ^ (r / 2) - z ^ (r / 2)) ^ 2) < ((2 * |y - z| ^ r) ^ (1 / r)) ^ e) := by
  have hp0 : 0 < p := by linarith
  have hr0' : 0 < r := by linarith
  have hd_mem : ∀ i, d₂ i ∈ Icc (0 : ℝ) 8 := fun i =>
    inf_mazurCost_mem_Icc_eight hp0 hr0' (hf i) (hg i) hOne hO (hd₂ i)
  obtain ⟨c_glob, hc_pos, _, hc_glob⟩ :=
    Scout4.Stability.global_of_bounded_sqDist hD_nn (fun i => (hd_mem i).1)
      (by norm_num : (0 : ℝ) < 8) (fun i => (hd_mem i).2) hr₀ hk
      (fun i hi => (hloc i hi).1) hseq
  have hcompact : ∃ ε > 0, ∀ i, D i < ε → d₂ i ≤ r₀ := by
    refine ⟨c_glob * r₀, mul_pos hc_pos hr₀, fun i hi => ?_⟩
    by_contra! hgt
    have h1 : c_glob * r₀ < c_glob * d₂ i := mul_lt_mul_of_pos_left hgt hc_pos
    linarith [hc_glob i]
  obtain ⟨c, hc, C, hC, hmazur⟩ :=
    HlsLean.Global.global_mazur_bounds hr₀ hk (by norm_num : (0 : ℝ) < 8) hd_mem hD_le hloc hcompact
  have hCcomp_pos : 0 < max (HlsLean.Stability.comparison 2 p) (HlsLean.Stability.comparison 2 r) :=
    (HlsLean.Stability.comparison_pos two_pos hp0).trans_le (le_max_left _ _)
  refine ⟨hd_mem, ⟨c, hc, C, hC, hmazur, div_pos hc hCcomp_pos, fun i => ?_⟩,
    fun e he he' C' hC' => HlsLean.Stability.optimal_exponent hp he he' C' hC',
    fun e he he' C' hC' => HlsLean.Stability.optimal_exponent hr he he' C' hC'⟩
  exact (HlsLean.Global.sharp_hls_stability hp hr (hf i) (hg i) hO hc (hmazur i).1
    (hd₂ i) (hcost i)).2

end GlobalBianchiEgnellAndClarkson

end HlsLean.Foundations.StabilityFull
