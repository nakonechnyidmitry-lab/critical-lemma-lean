/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Adapted for rc2. Kept the local norm-power identities, used targeted
imports and added two translated formulations, following the chain rule in
Google DeepMind's 2607.05922 Differentiability.lean. -/
module
public import Mathlib.Analysis.InnerProductSpace.NormPow
public section
noncomputable section
namespace Scout3
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem contDiffAt_norm_rpow_of_ne {n : WithTop ℕ∞} (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : E ↦ ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)
theorem hasFDerivAt_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert! (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- The Fréchet derivative of an arbitrary real power of the norm away from the origin. -/
theorem fderiv_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x = (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x :=
  (hasFDerivAt_norm_rpow_of_ne p hx).fderiv
theorem norm_fderiv_norm_rpow_of_ne (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E ↦ ‖y‖ ^ p) x‖ = |p| * ‖x‖ ^ (p - 1) := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp : p - 2 + 1 = p - 1 := by ring
  rw [fderiv_norm_rpow_of_ne p hx, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx'.le _), mul_assoc, ← Real.rpow_add_one hx'.ne', hp]

theorem contDiffAt_norm_sub_rpow_of_ne {n : ℕ∞ω} (p : ℝ) {x y : E} (hne : x ≠ y) :
    ContDiffAt ℝ n (fun z : E => ‖z - y‖ ^ p) x :=
  (contDiffAt_norm_rpow_of_ne p (sub_ne_zero.mpr hne)).comp x
    (contDiffAt_id.sub contDiffAt_const)

theorem hasFDerivAt_norm_sub_rpow_of_ne (p : ℝ) {x y : E} (hne : x ≠ y) :
    HasFDerivAt (fun z : E => ‖z - y‖ ^ p)
      ((p * ‖x - y‖ ^ (p - 2)) • innerSL ℝ (x - y)) x := by
  simpa [Function.comp_def] using
    (hasFDerivAt_norm_rpow_of_ne p (sub_ne_zero.mpr hne)).comp x ((hasFDerivAt_id x).sub_const y)
end Scout3
