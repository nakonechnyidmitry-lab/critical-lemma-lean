import HlsLean.Main
import Mathlib.Tactic.NormNum

/-!
# Concrete Off-Diagonal Fractional Application of Theorem 1

Instantiates `HlsLean.Main.theorem_1_global_uniqueness_all_orders` on the
unweighted fractional off-diagonal pair `n = 2`, `α = 1`, `p = 6/5`, `r = 3/2`
(where `1/p + 1/r = 5/6 + 2/3 = 3/2 = 1 + α/n`, neither exponent equals `2`,
and `α < 2` so `TP₂` fails).

No analytic hypotheses are passed as inputs: existence and orbit uniqueness
with common scale `a > 0`, common center `z ∈ ℝ²`, and exact scaling exponents
`5/3` and `4/3` follow directly from `BareExponents 2`.
-/

set_option autoImplicit false

open HlsLean.PureBare MeasureTheory

namespace Reader

noncomputable def e : BareExponents 2 where
  α := 1
  p := 6 / 5
  q := 3 / 2
  β := 0
  γ := 0
  hn := by norm_num
  hα_pos := by norm_num
  hα_lt := by norm_num
  hp := by norm_num
  hq := by norm_num
  hβ := by norm_num
  hγ := by norm_num
  hβγ_lt := by norm_num
  hβ_lt := by norm_num
  hγ_lt := by norm_num
  hcrit := by norm_num

theorem orbit :
    ∃ F G : RF 2, IsBareExtremal e F G ∧
      ∀ f g, IsBareExtremal e f g →
        ∃ (a : ℝ) (z : X 2), 0 < a ∧
          (∀ᵐ x, f x = a ^ ((5 : ℝ) / 3) * F (a • (x - z))) ∧
          (∀ᵐ x, g x = a ^ ((4 : ℝ) / 3) * G (a • (x - z))) := by
  obtain ⟨_, _, F, G, _, ext, _, _, _, same, _⟩ :=
    HlsLean.Main.theorem_1_global_uniqueness_all_orders e
  refine ⟨F, G, ext, ?_⟩
  intro f g opt
  obtain ⟨a, z, ha, _, hf, hg⟩ := same f g opt
  refine ⟨a, z, ha, ?_, ?_⟩
  · rw [show ((2 : ℕ) : ℝ) / e.p = (5 : ℝ) / 3 by norm_num [e]] at hf
    exact hf
  · rw [show ((2 : ℕ) : ℝ) / e.q = (4 : ℝ) / 3 by norm_num [e]] at hg
    exact hg

#print axioms orbit

end Reader
