import HlsLean.PureBareDefinitions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Small weights and translations in Theorem 5

The direction `v` can be any unit vector. In particular one can use
`EuclideanSpace.single ⟨0, e.hn⟩ 1`. The two radial densities are kept
separate, even when the two exponents happen to agree.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace InnerProductSpace InnerProduct

namespace HlsLean.PureBare

variable {n : ℕ}

/-! ## Varying exponents -/

def totalWeight (e : BareExponents n) : ℝ := e.β + e.γ

/-- Keep the order and the effective powers A and B fixed. -/
def based (e₀ e : BareExponents n) : Prop :=
  e.α = e₀.α ∧ e.a = e₀.a + e.β ∧ e.b = e₀.b + e.γ

theorem based_iff_inverse_shift (e₀ e : BareExponents n) :
    based e₀ e ↔ e.α = e₀.α ∧
      1 / e.p = 1 / e₀.p - e.β / n ∧ 1 / e.q = 1 / e₀.q - e.γ / n := by
  have dim := e₀.dim_pos.ne'
  rw [based, e.a_eq, e₀.a_eq, e.b_eq, e₀.b_eq]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [← mul_right_inj' dim (b := 1 / e.p), mul_sub _ (1 / e₀.p), mul_div_cancel₀ _ dim]
    constructor <;> intro h <;> linarith only [h]
  · rw [← mul_right_inj' dim (b := 1 / e.q), mul_sub _ (1 / e₀.q), mul_div_cancel₀ _ dim]
    constructor <;> intro h <;> linarith only [h]

/-- Approach zero through positive weights, allowing either one-weight face.
Positivity and convergence encode the right-hand limit along arbitrary sequences. -/
def SmallWeightSeq (e₀ : BareExponents n) (E : ℕ → BareExponents n) (b : ℝ) : Prop :=
  IsUnweightedSymmetric e₀ ∧ b ∈ Icc (0 : ℝ) 1 ∧
  (∀ k, based e₀ (E k)) ∧ (∀ k, IsWeighted (E k)) ∧
  Tendsto (fun k => totalWeight (E k)) atTop (𝓝 0) ∧
  Tendsto (fun k => (E k).β / totalWeight (E k)) atTop (𝓝 b)

theorem SmallWeightSeq.tendsto_right {e₀ : BareExponents n} {E : ℕ → BareExponents n}
    {b : ℝ} (h : SmallWeightSeq e₀ E b) :
    Tendsto (fun k => totalWeight (E k)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.2.2.2.2.1, Eventually.of_forall h.2.2.2.1⟩

theorem SmallWeightSeq.tendsto_gamma {e₀ : BareExponents n} {E : ℕ → BareExponents n}
    {b : ℝ} (h : SmallWeightSeq e₀ E b) :
    Tendsto (fun k => (E k).γ / totalWeight (E k)) atTop (𝓝 (1 - b)) := by
  refine (h.2.2.2.2.2.const_sub 1).congr' (Eventually.of_forall fun k => ?_)
  have p : 0 < totalWeight (E k) := h.2.2.2.1 k
  change 1 - (E k).β / totalWeight (E k) = (E k).γ / totalWeight (E k)
  rw [← div_self p.ne', ← sub_div, totalWeight, add_sub_cancel_left]

/-! ## The base optimizer and its translates -/

def CenteredPair (e₀ : BareExponents n) (F₀ G₀ : RF n) : Prop :=
  IsUnweightedSymmetric e₀ ∧ IsBareExtremal e₀ F₀ G₀ ∧
  IsRadialDecreasing F₀ ∧ IsRadialDecreasing G₀ ∧ MedianOne e₀ F₀

def m_thm5 (e₀ : BareExponents n) (F₀ : RF n) : RF n := fun x => F₀ x ^ e₀.p
def w_thm5 (e₀ : BareExponents n) (G₀ : RF n) : RF n := fun x => G₀ x ^ e₀.q

def L_m (m : RF n) (v : X n) (h : ℝ) : ℝ :=
  ∫ x, m x * Real.log (‖x + h • v‖ / ‖x‖)

def L_w (w : RF n) (v : X n) (h : ℝ) : ℝ := L_m w v h

def L (m w : RF n) (v : X n) (b h : ℝ) : ℝ :=
  b * L_m m v h + (1 - b) * L_w w v h

def dilation (m : RF n) (r : ℝ) (x : X n) : ℝ :=
  (r ^ n)⁻¹ * m (r⁻¹ • x)

/-- One squared L² cost at the specified length scale. -/
def transAt (m : RF n) (v : X n) (h r : ℝ) : ℝ :=
  ∫ x, (√(m (x - h • v)) - √(dilation m r x)) ^ 2

/-- Both slots use the same positive scale. The center stays at zero. -/
def D_sq (m w : RF n) (v : X n) (h : ℝ) : ℝ :=
  sInf ((fun r => transAt m v h r + transAt w v h r) '' Ioi 0)

theorem transAt_add {m : RF n} (even : ∀ x, m (-x) = m x) (v : X n) (h r : ℝ) :
    transAt m v h r = ∫ x, (√(m (x + h • v)) - √(dilation m r x)) ^ 2 := by
  let f := fun x => (√(m (x - h • v)) - √(dilation m r x)) ^ 2
  change (∫ x, f x) = _
  rw [← integral_neg_eq_self f]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [f, dilation]
  rw [show -x - h • v = -(x + h • v) by rw [sub_eq_add_neg, neg_add], even, smul_neg, even]

/-- The opposite translation convention gives the same distance for radial inputs. -/
theorem D_sq_add {m w : RF n} (hm : IsRadialDecreasing m) (hw : IsRadialDecreasing w)
    (v : X n) (h : ℝ) :
    D_sq m w v h = sInf ((fun r =>
      (∫ x, (√(m (x + h • v)) - √(dilation m r x)) ^ 2) +
      (∫ x, (√(w (x + h • v)) - √(dilation w r x)) ^ 2)) '' Ioi 0) := by
  have em (x : X n) := hm.1 _ _ (norm_neg x)
  have ew (x : X n) := hw.1 _ _ (norm_neg x)
  simp only [D_sq, transAt_add em, transAt_add ew]

def q_w (m w : RF n) (v : X n) (b h : ℝ) : ℝ :=
  L m w v b h / D_sq m w v h

def g_thm5 (m w : RF n) (v : X n) (b : ℝ) : ℝ :=
  sInf (q_w m w v b '' Ioi 0)

/-! ## The velocity and logarithmic variation at the origin -/

def I_m (m : RF n) (v : X n) : ℝ :=
  ∫ x, -deriv (fun t : ℝ => m (x + t • v)) 0 * (⟪v, x⟫_ℝ / ‖x‖ ^ 2)

def I_w (w : RF n) (v : X n) : ℝ := I_m w v

def N_slot (m : RF n) (v : X n) : ℝ :=
  ∫ x, deriv (fun t : ℝ => √(m (x + t • v))) 0 ^ 2

def N (m w : RF n) (v : X n) : ℝ := N_slot m v + N_slot w v

/-- The explicit candidate for the value of the continuous extension at zero. -/
def ℓ_thm5 (m w : RF n) (v : X n) (b : ℝ) : ℝ :=
  (b * I_m m v + (1 - b) * I_w w v) / (2 * N m w v)

/-- Assemble the three second-order asymptotics without evaluating the quotient at zero. -/
theorem tendsto_ℓ_thm5 {m w : RF n} {v : X n} (b : ℝ) (pos : 0 < N m w v)
    (hd : Tendsto (fun h => D_sq m w v h / h^2) (𝓝[>] 0) (𝓝 (N m w v)))
    (hm : Tendsto (fun h => L_m m v h / h^2) (𝓝[>] 0) (𝓝 (I_m m v / 2)))
    (hw : Tendsto (fun h => L_w w v h / h^2) (𝓝[>] 0) (𝓝 (I_w w v / 2))) :
    Tendsto (q_w m w v b) (𝓝[>] 0) (𝓝 (ℓ_thm5 m w v b)) := by
  have lim := ((hm.const_mul b).add (hw.const_mul (1 - b))).div hd pos.ne'
  rw [show ℓ_thm5 m w v b =
    (b * (I_m m v / 2) + (1 - b) * (I_w w v / 2)) / N m w v by unfold ℓ_thm5; ring]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  dsimp only [Pi.div_apply, q_w, L]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_div_div_cancel_right₀ (pow_ne_zero 2 (mem_Ioi.mp hh).ne')]

theorem ℓ_thm5_eq_limit {m w : RF n} {v : X n} (b : ℝ) (pos : 0 < N m w v)
    (hd : Tendsto (fun h => D_sq m w v h / h^2) (𝓝[>] 0) (𝓝 (N m w v)))
    (hm : Tendsto (fun h => L_m m v h / h^2) (𝓝[>] 0) (𝓝 (I_m m v / 2)))
    (hw : Tendsto (fun h => L_w w v h / h^2) (𝓝[>] 0) (𝓝 (I_w w v / 2))) :
    ℓ_thm5 m w v b = limUnder (𝓝[>] 0) (q_w m w v b) :=
  (tendsto_ℓ_thm5 b pos hd hm hw).limUnder_eq.symm

/-! ## Conformal reduction, with h = sinh u -/

def conformal (x : X n) : ℝ :=
  let f : RF n := fun y => ((1 + ‖y‖ ^ 2) ^ n)⁻¹
  (∫ y, f y)⁻¹ * f x

def H_n (n : ℕ) (u : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1))⁻¹ *
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 1) *
      (Real.cosh u + Real.sinh u * Real.cos t) ^ (-(n : ℝ) / 2)

def Q_n (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (Real.cosh u) / (4 * (1 - H_n n u))

def conformalSlope (n : ℕ) : ℝ := ((n : ℝ) + 1) / (n : ℝ) ^ 2

/-! ## The first angular sector of the physical coupling -/

/-- The odd sector on the line and radial multiples of linear forms in higher
dimensions. Passing to the closure of this span leaves the norm unchanged. -/
def firstSpace (μ : Measure (X n)) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {h : Lp ℝ 2 μ |
    if n = 1 then ∀ᵐ x ∂volume, h (-x) = -h x
    else ∃ l : X n, l ≠ 0 ∧ ∃ H : ℝ → ℝ, ∀ᵐ x ∂volume, h x = H ‖x‖ * ⟪l, x⟫_ℝ}

def C₁Norm {μ ν : Measure (X n)} (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) : ℝ :=
  ‖(C†).comp (firstSpace μ).subtypeL‖

/-- Physical realization of the normal norm σ and the degree-one norm z.
The same left mass normalizes both marginals. K is the critical eigenspace. -/
def AngularData (e : BareExponents n) (σ z : ℝ) : Prop :=
  ∃ U V F G : RF n, IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧
    IsCenteredNormalization e U V F G ∧
    ∃ μ ν : Measure (X n),
      (let a := mass e.P U
       μ = volume.withDensity (fun x => (ENNReal.ofReal a)⁻¹ * ‖U x‖ₑ ^ (e.P + 1)) ∧
       ν = volume.withDensity (fun y => (ENNReal.ofReal a)⁻¹ * ‖V y‖ₑ ^ (e.Q + 1))) ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
        (K : Submodule ℝ (Lp ℝ 2 μ)),
        (∀ k : Lp ℝ 2 ν, ∀ᵐ x ∂volume, C k x = (∫ y, rowL e V k x y) / U x) ∧
        IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
        C b = a ∧ (C†) a = b ∧
        (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
        (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
        Module.finrank ℝ K = (if 0 < totalWeight e then 1 else n + 1) ∧
        let W := ((ℝ ∙ a) ⊔ K)ᗮ
        let s := ‖(C†).comp W.subtypeL‖
        let c₀ := √((e.p - 1) * (e.q - 1))
        0 < s ∧ s < c₀ ∧ c₀ < 1 ∧
        (∃ x ∈ W, ‖x‖ = 1 ∧ ‖(C†) x‖ = s ∧ C ((C†) x) = s ^ 2 • x) ∧
        firstSpace μ ≤ W ∧ σ = s ∧ z = C₁Norm C

def angularGap (e : BareExponents n) (z : ℝ) : ℝ := 1 - e.P * e.Q * z ^ 2

def d_thm5 (p : ℝ) : ℝ := 2 * (p - 1) / p ^ 2

def angularSlope (e₀ : BareExponents n) (Λ : ℝ) : ℝ :=
  Λ * (1 / d_thm5 e₀.p + 1 / d_thm5 e₀.q)

/-! ## The three scalar classes

These real sets use windows on squared distance. The existing extended-real
coefficients use windows on distance. The transport lemmas keep the puncture
and justify passage through the two infima and the right limit.
-/

def ratioSet {A : Type} (unit : A → A → Prop) (δ D : A → A → ℝ) (S : Set ℝ) : Set ℝ :=
  {a | ∃ f g, unit f g ∧ 0 < D f g ∧ D f g ∈ S ∧ a = δ f g / D f g}

def ratios (e : BareExponents n) : Set ℝ → Set ℝ :=
  ratioSet (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)

def ratiosReal (e : BareExponents n) : Set ℝ → Set ℝ :=
  ratioSet (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)

def ratiosComplex (e : BareExponents n) : Set ℝ → Set ℝ :=
  ratioSet (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)

def ratioFamilies (e : BareExponents n) : Set (Set ℝ → Set ℝ) :=
  {ratios e, ratiosReal e, ratiosComplex e}

def localRatio (R : Set ℝ → Set ℝ) : ℝ :=
  liminf (fun r : ℝ => sInf (R (Iic (r ^ 2)))) (𝓝[>] 0)

end HlsLean.PureBare

end

/-! ## Imports and permitted postulates, including generated declarations -/

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let direct := env.header.imports.map (·.module)
  let base := `HlsLean.PureBareDefinitions
  unless direct.contains base do throwError "Missing pure base dictionary"
  for m in direct do
    unless m == base || #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf m) do
      throwError "Forbidden direct import {m}"
  for m in env.header.moduleNames do
    if m == `Mathlib || ((`HlsLean).isPrefixOf m && m != base) ||
        m.toString.startsWith "Scout" then throwError "Forbidden transitive import {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.map₂ do
    if info.isAxiom then throwError "Local postulate {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unexpected dependency {ax} in {name}"
    count := count + 1
  logInfo m!"PureBareThm5Defs checked {count} local declarations, imports {direct}, axioms ⊆ {allowed}."
