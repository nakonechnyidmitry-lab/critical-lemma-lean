/- SPDX-License-Identifier: Apache-2.0
Elementary bridges for real exponential modes and the left edge. -/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/- SPDX-License-Identifier: Apache-2.0
A bounded squared distance converts qualitative compactness to global coercivity.
The sequence assumption only needs one subsequence with distance tending to zero.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

namespace Scout4.Stability

theorem global_of_bounded_sqDist {X : Type*} {D R : X → ℝ} {B r c : ℝ}
    (hD : ∀ x, 0 ≤ D x) (hR : ∀ x, 0 ≤ R x) (hB : 0 < B) (hbound : ∀ x, R x ≤ B)
    (hr : 0 < r) (hc : 0 < c) (hloc : ∀ x, R x ≤ r → c * R x ≤ D x)
    (hseq : ∀ u : ℕ → X, Tendsto (D ∘ u) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (R ∘ u ∘ φ) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ C ≤ c ∧ ∀ x, C * R x ≤ D x := by
  have away : ∃ δ : ℝ, 0 < δ ∧ ∀ x, r < R x → δ ≤ D x := by
    by_contra! hn
    choose u hu hv using fun n : ℕ => hn (1 / ((n : ℝ) + 1)) (by positivity)
    have hlim : Tendsto (D ∘ u) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => hD (u n)) (fun n => (hv n).le)
    obtain ⟨φ, _, hφ⟩ := hseq u hlim
    obtain ⟨n, he⟩ := (hφ.eventually (gt_mem_nhds hr)).exists
    exact (hu (φ n)).not_ge (le_of_lt he)
  obtain ⟨δ, hd, ha⟩ := away
  refine ⟨min c (δ / B), lt_min hc (div_pos hd hB), min_le_left _ _, fun x => ?_⟩
  rcases le_or_gt (R x) r with hx | hx
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hR x)).trans (hloc x hx)
  · calc
      min c (δ / B) * R x ≤ (δ / B) * B :=
        mul_le_mul (min_le_right _ _) (hbound x) (hR x) (div_pos hd hB).le
      _ = δ := div_mul_cancel₀ _ hB.ne'
      _ ≤ D x := ha x hx

end Scout4.Stability

namespace Scout4.Edge

/-- The four inputs are L_A F, N_A H, N_B F, L_B H at the same cut. -/
theorem cutMode_deriv {A B t F H : ℝ} {l h r k : ℝ → ℝ}
    (hl : HasDerivAt l (F - A * l t) t) (hh : HasDerivAt h (A * h t - H) t)
    (hr : HasDerivAt r (B * r t - F) t) (hk : HasDerivAt k (H - B * k t) t) :
    HasDerivAt (fun s => A * (l s * h s) + B * (r s * k s))
      (F * (A * h t - B * k t) + H * (B * r t - A * l t)) t := by
  refine (HasDerivAt.add ((hl.mul hh).const_mul A) ((hr.mul hk).const_mul B)).congr_deriv ?_
  ring

theorem step_split (k : ℝ → ℝ) (t s : ℝ) :
    k (t - s) - (if 0 < s then 1 else 0) =
      (k (t - s) - (if t - s < 0 then 1 else 0)) +
      ((if t < s then 1 else 0) - (if 0 < s then 1 else 0)) := by
  simp only [sub_neg]
  ring

theorem step_sq (t s : ℝ) :
    ((if t < s then (1 : ℝ) else 0) - (if 0 < s then 1 else 0)) ^ 2 =
      if s ∈ Set.Ioc (min t 0) (max t 0) then 1 else 0 := by
  simp only [Set.mem_Ioc, min_lt_iff, le_max_iff]
  split_ifs <;> norm_num
  all_goals grind

theorem mass_one {m q n : ℝ} (hm : 0 < m) (hq : 0 < q) (hn : 0 < n)
    (e : n * m = n * m ^ (q + 1)) : m = 1 := by
  have h := mul_left_cancel₀ hn.ne' e
  rw [Real.rpow_add hm, Real.rpow_one] at h
  have h1 : m ^ q = 1 := mul_right_cancel₀ hm.ne' (by rw [← h, one_mul])
  exact (Real.rpow_left_inj hm.le zero_le_one hq.ne').mp (by rwa [Real.one_rpow])

end Scout4.Edge
