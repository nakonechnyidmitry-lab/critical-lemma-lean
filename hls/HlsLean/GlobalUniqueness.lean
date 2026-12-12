import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import HlsLean.HardyIsometry
import HlsLean.RieszSubharmonic
import HlsLean.OddReflection
import HlsLean.SecantTheoremB
import HlsLean.StabilityAndSW
import Mathlib.Topology.UnitInterval

/-!
# Global implications for the critical radial system

The statements below have explicit analytic inputs. In particular compactness,
the unitary operator realizations, charts, attainment, and the two-profile
operator-norm splitting are not asserted by the definitions of uniqueness.
Theorems are about the indicated realizations and normalized orbit spaces.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace InnerProduct ContDiff
namespace HlsLean.Global
open OddReflection

/-! ## Normalized radial spectrum -/

/-- Three concrete choices for the spherical mean. The first uses S⁰
and the second integrates over the polar angle in dimension m+2. -/
inductive SphericalMean where
  | rays (l : ℝ) (hl : 0 < l)
  | polar (m : ℕ) (α : ℝ) (ha : 0 < α) (ho : α ≤ 2)
  | series (n : ℕ) (α : ℝ) (ha : 0 < α) (ho : α ≤ min 2 (n : ℝ))

def SphericalMean.value : SphericalMean → ℝ → ℝ → ℝ
  | .rays l _ => Riesz.omegaOne l
  | .polar m α _ _ => Riesz.angular m α
  | .series n α _ _ => Riesz.omegaSer n α

theorem SphericalMean.pos (q : SphericalMean) {x y : ℝ} (h : x ∈ Ioo 0 y) :
    0 < q.value x y := by
  cases q with
  | rays l _ =>
    exact half_pos (add_pos (Real.rpow_pos_of_pos (sub_pos.mpr h.2) _)
      (Real.rpow_pos_of_pos (add_pos (h.1.trans h.2) h.1) _))
  | polar m α _ _ => exact Riesz.angular_pos m α h
  | series _ _ ha ho => exact Riesz.omega_pos ha ho h

theorem SphericalMean.mono (q : SphericalMean) (y : ℝ) :
    MonotoneOn (fun x => q.value x y) (Ioo 0 y) := by
  cases q with
  | rays _ h => exact (Riesz.omegaOne_strictMonoOn h y).monotoneOn
  | polar m _ _ ho => exact Riesz.angular_mono m ho y
  | series _ _ ha ho => exact Riesz.omega_mono ha ho y

/-- Spherical formula on the two open triangles. A value at equality
is immaterial for the two atomless measures. -/
structure Triangles (K : ℝ → ℝ → ℝ) where
  mean : SphericalMean
  mass : ℝ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  mpos : 0 < mass
  xpos : ∀ r, 0 < r → 0 < X r
  ypos : ∀ s, 0 < s → 0 < Y s
  xdec : StrictAntiOn X (Ioi 0)
  ydec : StrictAntiOn Y (Ioi 0)
  left : ∀ x y, 0 < x → x < y →
    K x y = mass * mean.value x y / (X x * Y y)
  right : ∀ x y, 0 < x → x < y →
    K y x = mass * mean.value x y / (Y x * X y)

theorem triangle_strict {K : ℝ → ℝ → ℝ} (d : Triangles K) :
    Riesz.Smaller K ∧ Riesz.Smaller (Function.swap K) := by
  constructor
  · intro y hy x hx z hz h
    dsimp only
    rw [d.left _ _ hx.1 hx.2, d.left _ _ hz.1 hz.2]
    exact Riesz.kernel_strictMonoOn (Ω := d.mean.value) (X := d.X) (Y := d.Y) d.mpos
      (fun _ hr => d.mean.pos hr) (d.mean.mono y)
      (fun r hr => d.xpos r hr.1) (d.xdec.mono Ioo_subset_Ioi_self) (d.ypos y hy) hx hz h
  · intro y hy x hx z hz h
    dsimp only [Function.swap]
    rw [d.right _ _ hx.1 hx.2, d.right _ _ hz.1 hz.2]
    exact Riesz.kernel_strictMonoOn (Ω := d.mean.value) (X := d.Y) (Y := d.X) d.mpos
      (fun _ hr => d.mean.pos hr) (d.mean.mono y)
      (fun r hr => d.ypos r hr.1) (d.ydec.mono Ioo_subset_Ioi_self) (d.xpos y hy) hx hz h

/-- The raw conditional operator and its probability law. -/
structure RadialData where
  μ : Measure ℝ
  ν : Measure ℝ
  probμ : IsProbabilityMeasure μ
  probν : IsProbabilityMeasure ν
  atomμ : NullSingletonClass μ
  atomν : NullSingletonClass ν
  suppμ : ∀ᵐ x ∂μ, 0 < x
  suppν : ∀ᵐ y ∂ν, 0 < y
  fullμ : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ (Ioo a b)
  fullν : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Ioo a b)
  K : ℝ → ℝ → ℝ
  law : Hardy.Law μ ν K
  geometry : Nonempty (Triangles K) ∨
    (Hardy.TP2 K ∧ Hardy.OverlapStrict K ∧ ∀ x y, 0 < K x y)
  C : Riesz.L2 ν →L[ℝ] Riesz.L2 μ
  measurable : Measurable (Function.uncurry K)
  compactC : IsCompactOperator C
  reprC : Riesz.Represents C K
namespace RadialData
variable (D : RadialData)

def T := @Riesz.conjugate D.μ D.ν D.probμ D.probν D.atomμ D.atomν D.C
def second := ‖D.T‖ ^ 2

theorem positive : ∀ᵐ x ∂D.μ, ∀ᵐ y ∂D.ν, 0 < D.K x y := by
  let _ := D.atomν
  rcases D.geometry with ⟨⟨d⟩⟩ | ⟨_,_,hp⟩
  · filter_upwards [D.suppμ] with x hx
    filter_upwards [D.suppν, D.ν.ae_ne x] with y hy hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [d.right _ _ hy h]
      exact div_pos (mul_pos d.mpos (d.mean.pos ⟨hy,h⟩))
        (mul_pos (d.ypos _ hy) (d.xpos _ hx))
    · rw [d.left _ _ hx h]
      exact div_pos (mul_pos d.mpos (d.mean.pos ⟨hx,h⟩))
        (mul_pos (d.xpos _ hx) (d.ypos _ hy))
  · exact ae_of_all _ fun x => ae_of_all _ (hp x)

theorem hardy_positive : ∀ᵐ x ∂D.μ, ∀ᵐ y ∂D.ν, 0 < Hardy.L D.μ D.ν D.K x y := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  rcases D.geometry with ⟨⟨d⟩⟩ | ⟨tp,strict,hp⟩
  · obtain ⟨hx,hy⟩ := triangle_strict d
    exact Riesz.L_pos D.law hx hy D.suppμ D.suppν
  · filter_upwards [D.suppμ,D.law.row] with x hx hr
    filter_upwards [D.suppν,D.law.col] with y hy hc
    have h := lt_min hx hy
    exact Hardy.tp2_transfer tp strict D.law hp hr hc
      (Hardy.M_pos ((D.fullμ _ _ le_rfl h).trans_le (measure_mono Ioo_subset_Iio_self)))
      (Hardy.M_pos ((D.fullν _ _ le_rfl h).trans_le (measure_mono Ioo_subset_Iio_self)))

theorem compactT : IsCompactOperator D.T := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  exact Riesz.compact_conjugate D.compactC

theorem reprT : Riesz.Represents D.T (Hardy.L D.μ D.ν D.K) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  exact Riesz.represents_conjugate D.law D.measurable
    (D.positive.mono fun _ h => h.mono fun _ h' => h'.le) D.reprC

/-- Pick the positive unit left singular vector of the conjugate and
compress the range onto its orthogonal complement. The norm of this
compression is the next singular value, with multiplicity. -/
theorem principal_exists :
    ∃ v : Riesz.L2 D.μ, ‖v‖ = 1 ∧ (∀ᵐ x ∂D.μ, 0 < v x) ∧ ‖(D.T†) v‖ = ‖D.T‖ ∧
      ∀ u : Riesz.L2 D.μ, ‖u‖ = 1 → ⟪u,v⟫ = 0 → ‖(D.T†) u‖ < ‖D.T‖ := by
  let _ := D.probμ
  let _ := D.probν
  exact (Riesz.radial_simplicity D.compactT D.reprT D.hardy_positive).2

def principal := D.principal_exists.choose
abbrev complement := (ℝ ∙ D.principal)ᗮ
def third := ‖D.complement.orthogonalProjectionOnto ∘L D.T‖ ^ 2

theorem third_lt : D.third < D.second := by
  let _ := D.probμ
  let _ := D.probν
  have ht := Riesz.norm_positive D.reprT D.hardy_positive
  let B := D.complement.orthogonalProjectionOnto ∘L D.T
  change ‖B‖ ^ 2 < ‖D.T‖ ^ 2
  refine pow_lt_pow_left₀ ?_ (norm_nonneg B) (by decide : (2:ℕ) ≠ 0)
  by_cases h : 0 < ‖B‖
  · obtain ⟨u,hu,he⟩ := Riesz.compact_max (D.compactT.clm_comp
      D.complement.orthogonalProjectionOnto) h
    have ho : ⟪(u : Riesz.L2 D.μ),D.principal⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp u.property _
        (Submodule.mem_span_singleton_self _)
    change ‖B‖ < ‖D.T‖
    rw [← he, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto]
    exact D.principal_exists.choose_spec.2.2.2 u hu ho
  · exact (le_of_not_gt h).trans_lt ht

theorem normalized : ‖D.C‖ = 1 := by
  let _ := D.probμ
  let _ := D.probν
  exact (Riesz.centered_strict D.law D.measurable D.positive D.reprC D.compactC).1

/-- The top level on the centered space is the norm of the conjugate. -/
theorem second_lt : D.second < 1 := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have h : ‖D.T‖ < 1 := (Riesz.second_radial D.law D.measurable D.positive
    D.reprC D.compactC D.hardy_positive).2.2.1
  exact (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).trans_eq (one_pow 2)

/-- Theorem 1(i). Both inequalities follow from strict positivity and compactness. -/
theorem gap : D.third < D.second ∧ D.second < 1 := ⟨D.third_lt,D.second_lt⟩

theorem morse_gap {p : ℝ} (hp : 0 < p) (hm : p * D.second = 1) : p * D.third < 1 :=
  (mul_lt_mul_of_pos_left D.gap.1 hp).trans_eq hm

theorem centered_eigen {p : ℝ} (hne : p ≠ 1) {f : Riesz.L2 D.μ}
    (he : f = p • D.C ((D.C†) f)) : Riesz.Centered f := by
  let _ := D.probμ
  let _ := D.probν
  have cen : Riesz.Centered f := by
    have eq := congrArg (fun u => ⟪u,Riesz.unitFn D.μ⟫) he
    have col := Riesz.col_unit D.law D.measurable
      (D.positive.mono fun _ hh => hh.mono fun _ hh' => hh'.le) D.reprC
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      col, ContinuousLinearMap.adjoint_inner_left, Riesz.row_unit D.law D.reprC,
      Riesz.unit_inner] at eq
    exact (mul_eq_zero.mp (show (p-1) * (∫ t, f t ∂D.μ) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hne)
  exact cen

/-- Locate a nonconstant Gram eigenvector. Either it has the second
eigenvalue or its Hardy transform is in the orthogonal compression defining
the third level. In particular, tracking a dilation mode does not require
an additional spectral dichotomy as input. -/
theorem occurrence {p : ℝ} (hp : 0 < p) (hne : p ≠ 1)
    {f : Riesz.L2 D.μ} (hf : f ≠ 0) (he : f = p • D.C ((D.C†) f)) :
    p * D.second = 1 ∨ 1 ≤ p * D.third := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have cen := D.centered_eigen hne he
  have right : Riesz.Centered ((D.C†) f) := by
    unfold Riesz.Centered
    rw [← Riesz.unit_inner, ContinuousLinearMap.adjoint_inner_left,
      Riesz.row_unit D.law D.reprC,Riesz.unit_inner]
    exact cen
  let x := Riesz.Dop D.μ f
  have nx : x ≠ 0 := by
    intro h
    unfold x at h
    exact hf (by rw [← Riesz.Dop_inverse cen, h, map_zero])
  have eq : x = p • D.T ((D.T†) x) := by
    simp only [x, T, Riesz.conjugate, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_apply,
      Riesz.Dop_inverse cen, Riesz.Dop_inverse right]
    exact (congrArg (Riesz.Dop D.μ) he).trans (map_smul _ _ _)
  have ht := Riesz.norm_positive D.reprT D.hardy_positive
  have top : D.T ((D.T†) D.principal) = D.second • D.principal :=
    Riesz.gram_top ht D.principal_exists.choose_spec.1 D.principal_exists.choose_spec.2.2.1
  have ip := congrArg (fun y => ⟪y,D.principal⟫) eq
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right D.T,
    ContinuousLinearMap.adjoint_inner_left D.T, top, real_inner_smul_right] at ip
  by_cases h : p * D.second = 1
  · exact Or.inl h
  right
  have hz : ⟪x,D.principal⟫ = 0 :=
    (mul_eq_zero.mp (show (p * D.second - 1) * ⟪x,D.principal⟫ = 0 by
      rw [sub_mul,one_mul,mul_assoc,← ip,sub_self])).resolve_left (sub_ne_zero.mpr h)
  let z : D.complement := ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hz⟩
  let B := D.complement.orthogonalProjectionOnto ∘L D.T
  have bound : ‖(D.T†) x‖ ≤ ‖B‖ * ‖x‖ := by
    have b : ‖(B†) z‖ ≤ ‖B‖ * ‖z‖ := by simpa using (B†).le_opNorm z
    unfold B at b
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto] at b
    exact b
  have en := congrArg (fun y => ⟪y,x⟫) eq
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right D.T,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at en
  have le := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) hp.le
  rw [← en,mul_pow,← mul_assoc] at le
  exact le_of_mul_le_mul_right (by rw [one_mul]; exact le) (pow_pos (norm_pos_iff.mpr nx) 2)

end RadialData


/-! ## Full kernel from the radial sector -/

section Kernel
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the radial part of the kernel, J is the faithful Hardy transform of
the centered left vector. The last identity is its linearized equation at
the threshold 1/(PQ), before imposing the Morse condition. -/
structure RadialSector (D : RadialData) (pq : ℝ) (M : Submodule ℝ H)
    (R : E → H ≃ₗᵢ[ℝ] H) (d : H) where
  scale : d ∈ M
  radial : Radial R d
  nonzero : d ≠ 0
  J : H →ₗ[ℝ] Riesz.L2 D.μ
  faithful : ∀ x ∈ M, Radial R x → J x = 0 → x = 0
  threshold : ∀ x ∈ M, Radial R x → pq * ‖(D.T†) (J x)‖ ^ 2 = ‖J x‖ ^ 2

/-- Build the transformed sector directly from the two ordinary
linearized equations. Centering follows by testing against constants. -/
def RadialSector.of_equations {D : RadialData} {P Q : ℝ} {M : Submodule ℝ H}
    {R : E → H ≃ₗᵢ[ℝ] H} {d : H} (hpq : 1 < P*Q)
    (hd : d ∈ M) (hr : Radial R d) (hn : d ≠ 0)
    (X : H →ₗ[ℝ] Riesz.L2 D.μ) (Y : H → Riesz.L2 D.ν)
    (faithful : ∀ x ∈ M, Radial R x → X x = 0 → Y x = 0 → x = 0)
    (left : ∀ x ∈ M, Radial R x → X x = Q • D.C (Y x))
    (right : ∀ x ∈ M, Radial R x → Y x = P • (D.C†) (X x)) :
    RadialSector D (P*Q) M R d := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  let _ := D.atomν
  have gram (x : H) (hx : x ∈ M) (h : Radial R x) :
      X x = (P*Q) • D.C ((D.C†) (X x)) := by
    calc
      _ = Q • D.C (Y x) := left x hx h
      _ = _ := by rw [right x hx h, map_smul, smul_smul, mul_comm Q]
  have centered (x : H) (hx : x ∈ M) (h : Radial R x) : Riesz.Centered (X x) :=
    D.centered_eigen hpq.ne' (gram x hx h)
  refine ⟨hd,hr,hn,(Riesz.Dop D.μ).toLinearMap.comp X,?_,?_⟩
  · intro x hx h hz
    change Riesz.Dop D.μ (X x) = 0 at hz
    have z : X x = 0 := by rw [← Riesz.Dop_inverse (centered x hx h), hz, map_zero]
    exact faithful x hx h z (by rw [right x hx h, z, map_zero, smul_zero])
  · intro x hx h
    change P * Q * ‖(D.T†) (Riesz.Dop D.μ (X x))‖ ^ 2 = ‖Riesz.Dop D.μ (X x)‖ ^ 2
    have he := congrArg (fun u => ⟪u,X x⟫) (gram x hx h)
    rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    have norm := (Riesz.lift_centered (Riesz.Dop D.μ (X x))).2
    rw [Riesz.Dop_inverse (centered x hx h)] at norm
    unfold RadialData.T
    rw [Riesz.transfer_norm D.law D.reprC (centered x hx h), ← norm]
    exact he.symm

omit [InnerProductSpace ℝ E] in
theorem dilation_line {D : RadialData} {pq : ℝ} {M : Submodule ℝ H}
    {R : E → H ≃ₗᵢ[ℝ] H} {d : H} (S : RadialSector D pq M R d)
    (hp : 0 < pq) (hm : pq * D.second = 1) : DilationLine M R d := by
  let _ := D.probμ
  let _ := D.probν
  obtain ⟨v,_,_,_,below⟩ := Riesz.radial_gap D.compactT D.reprT D.hardy_positive
  have zero (x : H) (hx : x ∈ M) (hr : Radial R x) (ho : ⟪S.J x,v⟫ = 0) : x = 0 := by
    apply S.faithful x hx hr
    by_contra hn
    let a := ‖S.J x‖⁻¹
    have norm : ‖S.J (a • x)‖ = 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    have hrad : Radial R (a • x) := fun e he => by rw [map_smul, hr e he]
    have eq := S.threshold _ (M.smul_mem a hx) hrad
    rw [norm, one_pow] at eq
    have lt := below _ norm (by rw [map_smul, real_inner_smul_left, ho, mul_zero])
    exact (mul_lt_mul_of_pos_left lt hp).ne (eq.trans hm.symm)
  have hd : ⟪S.J d,v⟫ ≠ 0 := fun h => S.nonzero (zero _ S.scale S.radial h)
  refine ⟨S.nonzero,S.scale,S.radial,?_⟩
  intro x hx hr
  let a := ⟪S.J x,v⟫ / ⟪S.J d,v⟫
  refine ⟨a, sub_eq_zero.mp (zero _ (M.sub_mem hx (M.smul_mem a S.scale)) ?_ ?_)⟩
  · intro e he
    rw [map_sub, map_smul, hr e he, S.radial e he]
  · rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hd, sub_self]

/-- Theorem 2(i). The column map consists of all translations and the
common dilation. -/
theorem full_nonradial_nondegeneracy [FiniteDimensional ℝ E] {D : RadialData}
    {P Q : ℝ} (hpq : 1 < P*Q) (hm : P*Q * D.second = 1)
    (S : System E H) {d : H} (sector : RadialSector D (P*Q) S.ker S.R d) :
    P*Q * D.third < 1 ∧ S.ker = LinearMap.range (modes S d) ∧
    Module.finrank ℝ S.ker = Module.finrank ℝ E + 1 :=
  ⟨D.morse_gap (zero_lt_one.trans hpq) hm,
    full_kernel S (dilation_line sector (zero_lt_one.trans hpq) hm)⟩

/-- Theorem 5(ii). At positive total weight, only the dilation survives. -/
theorem weighted_nondegeneracy {D : RadialData} {P Q β γ : ℝ}
    (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : 0 < β+γ)
    (hm : P*Q * D.second = 1) (W : WeightedSystem E H P Q β γ)
    {d : H} (sector : RadialSector D (P*Q) W.ker W.R d) :
    P*Q * D.third < 1 ∧ W.ker = ℝ ∙ d ∧ Module.finrank ℝ W.ker = 1 :=
  ⟨D.morse_gap (mul_pos hp hq) hm,
    weighted_kernel W hp hq hb hg hs (dilation_line sector (mul_pos hp hq) hm)⟩

theorem hls_kernel_dimension {n : ℕ} {D : RadialData} {P Q : ℝ}
    (hpq : 1 < P*Q) (hm : P*Q * D.second = 1)
    (S : System (EuclideanSpace ℝ (Fin n)) H) {d : H}
    (sector : RadialSector D (P*Q) S.ker S.R d) :
    Module.finrank ℝ S.ker = n + 1 := by
  simpa using (full_nonradial_nondegeneracy hpq hm S sector).2.2

alias stein_weiss_angular_gap := HlsLean.OddReflection.weighted_norm_gap

end Kernel

/-! ## Sliding spectra and their Hardy transforms -/

theorem hardy_primitive : Secant.PrimitivePrinciple := by
  intro d v
  let _ := v.finite
  let _ := v.atomless
  exact (Hardy.primitive v.mem v.centered v.oriented v.intervals).2

/-- The unsigned second vector in probability coordinates. The singular
equation for its Hardy transform is an analytic identification. No sign
of the transformed vector or monotonicity of its average is required. -/
structure SecondInput (D : RadialData) (d : Secant.Profile) where
  f : Secant.Profile
  mem : MemLp f 2 D.μ
  centered : (∫ x, f x ∂D.μ) = 0
  unit : (∫ x, f x ^ 2 ∂D.μ) = 1
  singular : ‖(D.C†) (mem.toLp f)‖ = ‖D.T‖
  majorant : ∃ C > 0, ∀ᵐ x ∂D.μ, x ≤ 1 → |f x| ≤ C * |d x|

theorem orient_second {D : RadialData} {d : Secant.Profile} (a : SecondInput D d) :
    Nonempty (Secant.SecondVector d) := by
  let _ := D.probμ
  let _ := D.probν
  let _ := D.atomμ
  obtain ⟨hmem,he⟩ := Hardy.isometry a.mem a.centered
  let u : Riesz.L2 D.μ := hmem.toLp _
  have hu : u =ᵐ[D.μ] Hardy.D D.μ a.f := hmem.coeFn_toLp
  have hn : ‖u‖ = 1 := by
    have h : ‖u‖ ^ 2 = 1 := (Riesz.sq_norm u).trans
      ((integral_congr_ae (hu.pow_const 2)).trans (he.trans a.unit))
    nlinarith [norm_nonneg u]
  let _ := D.atomν
  let f := a.mem.toLp a.f
  have hf : f =ᵐ[D.μ] a.f := a.mem.coeFn_toLp
  have cen : Riesz.Centered f := (integral_congr_ae hf).trans a.centered
  have hD : Riesz.Dop D.μ f = u :=
    Lp.ext ((Riesz.Dop_apply f).trans ((Riesz.D_congr hf).trans hu.symm))
  have top : ‖(D.T†) u‖ = ‖D.T‖ := by
    rw [← hD]
    exact (Riesz.transfer_norm D.law D.reprC cen).trans a.singular
  rcases Riesz.left_sign D.reprT D.hardy_positive hn top with h | h
  · refine ⟨⟨D.μ,inferInstance,D.atomμ,D.suppμ,D.fullμ,a.f,a.mem,a.centered,?_,a.majorant⟩⟩
    exact (h.and hu).mono fun _ hx => hx.1.trans_eq hx.2
  · refine ⟨⟨D.μ,inferInstance,D.atomμ,D.suppμ,D.fullμ,-a.f,a.mem.neg,?_,?_,?_⟩⟩
    · simp only [Pi.neg_apply, integral_neg, a.centered, neg_zero]
    · filter_upwards [h, hu, Lp.coeFn_neg u] with x hx he' hn'
      rw [hn', Pi.neg_apply, he'] at hx
      simp only [Hardy.D, Hardy.H, Hardy.M] at hx
      simp only [Pi.neg_apply, Secant.average, integral_neg, mul_neg]
      linarith
    · simpa only [Pi.neg_apply, abs_neg] using a.majorant

section Sliding
variable {π : Secant.Parameters} {z w : Secant.Solution π}

/-- Singular-value normalization and the unitary correspondence at each
relative scale. The right vector uses the transposed realization. -/
structure SlidingInput (S : Secant.Spectrum z w) where
  radial : ℝ → RadialData
  positive : ∀ h, 0 < S.s₁ h
  nonneg : ∀ h, 0 ≤ S.s₂ h ∧ 0 ≤ S.s₃ h
  values : ∀ h, Secant.Decreasing (Secant.leftWeight z w h) →
    Secant.Decreasing (Secant.rightWeight z w h) →
    S.s₂ h ^ 2 = S.s₁ h ^ 2 * (radial h).second ∧
    S.s₃ h ^ 2 = S.s₁ h ^ 2 * (radial h).third
  vectors : ∀ h, Secant.UnitPair z w h → S.s₂ h = 1 →
    SecondInput (radial h) (Secant.dilate π.A h w.X - z.X) ×
      (Σ D : RadialData, SecondInput D (Secant.dilate π.B h w.Y - z.Y))

theorem sliding_gaps {S : Secant.Spectrum z w} (A : SlidingInput S) : Secant.Gaps S := by
  intro h hx hy
  obtain ⟨e₂,e₃⟩ := A.values h hx hy
  obtain ⟨h₂,h₁⟩ := (A.radial h).gap
  have hp := sq_pos_of_pos (A.positive h)
  constructor
  · have lt : S.s₃ h ^ 2 < S.s₂ h ^ 2 := by
      rw [e₃,e₂]
      exact mul_lt_mul_of_pos_left h₂ hp
    exact lt_of_not_ge fun h' => lt.not_ge (pow_le_pow_left₀ (A.nonneg h).1 h' 2)
  · have lt : S.s₂ h ^ 2 < S.s₁ h ^ 2 := by
      rw [e₂]
      exact mul_lt_of_lt_one_right hp h₁
    exact lt_of_not_ge fun h' => lt.not_ge (pow_le_pow_left₀ (A.positive h).le h' 2)

theorem sliding_modes {S : Secant.Spectrum z w} (A : SlidingInput S) : Secant.SecondModes S := by
  intro h hu he
  obtain ⟨a,_,b⟩ := A.vectors h hu he
  exact ⟨orient_second a, orient_second b⟩

def FiniteCenter (z w : Secant.Solution π) :=
  (Secant.Center z.X ∧ Secant.Center w.X) ∨ (Secant.Center z.Y ∧ Secant.Center w.Y)

/-- The scale comparison itself, with no index restriction. -/
theorem unique_scale {S : Secant.Spectrum z w} (A : SlidingInput S) (hc : FiniteCenter z w) :
    ∃ h, Secant.SameScale z w h :=
  Secant.sliding_secants hardy_primitive S (sliding_gaps A) (sliding_modes A) hc

/-- Theorem 3(i) for centered profiles, also valid with both Stein-Weiss
weights. The last equalities identify the self-secant at zero. -/
theorem all_solutions_classification {S : Secant.Spectrum z w} (A : SlidingInput S)
    (hc : FiniteCenter z w) {B : Secant.Spectrum z z} (self : SlidingInput B)
    (norm : B.s₁ 0 ^ 2 = π.P * π.Q) :
    (∃ h, Secant.SameScale z w h) ∧
    π.P * π.Q * (self.radial 0).second = 1 ∧ π.P * π.Q * (self.radial 0).third < 1 := by
  have one := (Secant.self_second B (sliding_gaps self)).1
  have he := (self.values 0 (Secant.weights z z 0).1 (Secant.weights z z 0).2).1
  rw [one, one_pow, norm] at he
  exact ⟨unique_scale A hc,he.symm,(self.radial 0).morse_gap (zero_lt_one.trans π.pq) he.symm⟩

/-- Undo the factor r^β. The translated cylindrical exponent A becomes
the physical exponent a = A + β. -/
theorem physical_dilate (A β h : ℝ) (X : Secant.Profile) {r : ℝ} (hr : 0 < r) :
    Secant.physical β (Secant.dilate A h X) r =
      Real.exp h ^ (A + β) * Secant.physical β X (Real.exp h * r) := by
  unfold Secant.physical Secant.factor Secant.dilate
  have hs := Real.exp_pos h
  rw [Real.mul_rpow hs.le hr.le, Real.rpow_def_of_pos hs,
    Real.rpow_def_of_pos hs, Real.log_exp, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← Real.exp_add, show h * (A + β) + h * -β = A*h by ring]
  ring

/-- The common dilation in the original physical profiles. -/
theorem all_solutions_dilation {S : Secant.Spectrum z w} (A : SlidingInput S)
    (hc : FiniteCenter z w) :
    ∃ ρ > (0 : ℝ), ∀ r > 0,
      Secant.physical π.β z.X r =
        ρ ^ (π.A + π.β) * Secant.physical π.β w.X (ρ * r) ∧
      Secant.physical π.γ z.Y r =
        ρ ^ (π.B + π.γ) * Secant.physical π.γ w.Y (ρ * r) := by
  obtain ⟨h,hx,hy⟩ := unique_scale A hc
  refine ⟨Real.exp h, Real.exp_pos _, ?_⟩
  intro r hr
  rw [← physical_dilate _ _ _ _ hr, ← physical_dilate _ _ _ _ hr]
  exact ⟨congrArg (Secant.factor π.β r * ·) (hx hr).symm,
    congrArg (Secant.factor π.γ r * ·) (hy hr).symm⟩

end Sliding


/-! ## Compact continuation and the conformal anchor -/

abbrev Segment := Set.Icc (0 : ℝ) 1
section Continuation
variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]

/-- Z is the space of centered, median-normalized profiles along the parameter
segment. Optimizers are recorded as their Euler-Lagrange representatives.
Charts are for *all* nearby solutions, before tracking the index. -/
structure Path (Z : Type*) [TopologicalSpace Z] where
  sol : Segment → Set Z
  opt : Segment → Set Z
  pq : Segment → ℝ
  radial : Segment → Z → RadialData
  hyperbola : ∀ s, 1 < pq s
  attained : ∀ s, (opt s).Nonempty
  euler : ∀ s, opt s ⊆ sol s
  variation : ∀ s, ∀ x ∈ opt s, pq s * (radial s x).second ≤ 1
  scale : ∀ s, ∀ x ∈ sol s, ∃ f : Riesz.L2 (radial s x).μ,
    f ≠ 0 ∧ f = pq s • (radial s x).C (((radial s x).C†) f)
  compact : IsCompact (Secant.familyGraph
    (fun s => {x ∈ sol s | pq s * (radial s x).second = 1}))
  halfLine : ∀ s, ∀ x ∈ sol s, pq s * (radial s x).second = 1 →
    pq s * (radial s x).third < 1 → Secant.Chart sol s x
  continuity : ∀ s, ∀ x ∈ sol s,
    ContinuousWithinAt (fun p : Segment × Z => pq p.1 * (radial p.1 p.2).third)
      (Secant.familyGraph sol) (s,x)

omit [T2Space Z] in
theorem Path.dilation (B : Path Z) (s : Segment) (x : Z) (hx : x ∈ B.sol s) :
    B.pq s * (B.radial s x).second = 1 ∨ 1 ≤ B.pq s * (B.radial s x).third := by
  obtain ⟨f,hf,he⟩ := B.scale s x hx
  exact (B.radial s x).occurrence (zero_lt_one.trans (B.hyperbola s))
    (B.hyperbola s).ne' hf he

def Path.morse (B : Path Z) (s : Segment) : Set Z :=
  {x ∈ B.sol s | B.pq s * (B.radial s x).second = 1}

omit [T2Space Z] in
theorem extremizer_morse (B : Path Z) (s : Segment) : B.opt s ⊆ B.morse s := by
  intro x hx
  have hs := B.euler s hx
  refine ⟨hs,(B.dilation s x hs).resolve_right ?_⟩
  exact ((mul_lt_mul_of_pos_left (B.radial s x).gap.1
    (zero_lt_one.trans (B.hyperbola s))).trans_le (B.variation s x hx)).not_ge

/-- The open condition on the third singular value keeps each local
branch at Morse index one because the dilation eigenvalue persists. -/
def morse_chart (B : Path Z) (s : Segment) (x : B.morse s) :
    Secant.Chart B.morse s x := by
  have gap := (B.radial s x).morse_gap (zero_lt_one.trans (B.hyperbola s)) x.property.2
  let c := B.halfLine s x x.property.1 x.property.2 gap
  refine ⟨c.U,c.op,c.mem,c.branch,c.base,c.cont,?_,?_⟩
  · have tend : Tendsto (fun t => (t,c.branch t)) (𝓝 s)
        (𝓝[Secant.familyGraph B.sol] (s,x.val)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [c.base, id_eq] using (tendsto_id.prodMk_nhds c.cont.tendsto),c.solves⟩
    have lt := ((B.continuity s x x.property.1).tendsto.comp tend).eventually
      (gt_mem_nhds gap)
    filter_upwards [c.solves,lt] with t ht h
    exact ⟨ht,(B.dilation t _ ht).resolve_right (not_le.mpr h)⟩
  · filter_upwards [c.isolated] with t ht
    exact fun y hy => ht y hy.1

/-- At the conformal starting point, use the actual secant comparison.
Median normalization removes the remaining dilation freedom. -/
structure Anchor (B : Path Z) where
  π : Secant.Parameters
  profile : B.morse 0 → Secant.Solution π
  spectrum : ∀ x y, Secant.Spectrum (profile x) (profile y)
  input : ∀ x y, SlidingInput (spectrum x y)
  center : ∀ x y, FiniteCenter (profile x) (profile y)
  median : ∀ x y h, Secant.SameScale (profile x) (profile y) h → x = y

omit [T2Space Z] in
theorem anchor_count (B : Path Z) (A : Anchor B) : Nat.card (B.morse 0) = 1 := by
  obtain ⟨x,hx⟩ := B.attained 0
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun z w => ?_⟩,⟨⟨x,extremizer_morse B 0 hx⟩⟩⟩
  obtain ⟨h,he⟩ := unique_scale (A.input z w) (A.center z w)
  exact A.median _ _ h he

/-- Theorem 1. Both the normalized Morse-one fiber and the extremizer
fiber are the same singleton at every point of the closed parameter path. -/
theorem global_hls_uniqueness (B : Path Z) (A : Anchor B) (s : Segment) :
    (∀ z ∈ B.sol s, (B.radial s z).third < (B.radial s z).second ∧
      (B.radial s z).second < 1) ∧
    ∃ x, B.morse s = {x} ∧ B.opt s = {x} ∧
      B.pq s * (B.radial s x).second = 1 ∧ B.pq s * (B.radial s x).third < 1 := by
  have count : Nat.card (B.morse s) = 1 :=
    (Secant.branch_counting (F := B.morse) B.compact (morse_chart B) s 0).trans (anchor_count B A)
  obtain ⟨x,hx⟩ := B.attained s
  have hm := extremizer_morse B s hx
  have sub := (Nat.card_eq_one_iff_unique.mp count).1
  have eq (y : Z) (hy : y ∈ B.morse s) : y = x :=
    congrArg Subtype.val (sub.elim (⟨y,hy⟩ : B.morse s) ⟨x,hm⟩)
  refine ⟨fun z _ => (B.radial s z).gap, x, ?_, ?_, hm.2,
    (B.radial s x).morse_gap (zero_lt_one.trans (B.hyperbola s)) hm.2⟩
  · exact Subset.antisymm (fun y hy => eq y hy) (singleton_subset_iff.mpr hm)
  · exact Subset.antisymm (fun y hy => eq y (extremizer_morse B s hy)) (singleton_subset_iff.mpr hx)

/-- The same path argument includes the doubly weighted case. -/
alias stein_weiss_uniqueness := global_hls_uniqueness

/-- Uniform spectral gap on the open hyperbola from a continuous
extension and the two endpoint estimates. -/
theorem uniform_radial_gap (B : Path Z) (A : Anchor B) {g : ℝ → ℝ}
    (cont : ContinuousOn g (Icc 0 1)) (left : g 0 < 1) (right : g 1 < 1)
    (val : ∀ t : Segment, 0 < t.val → t.val < 1 → ∀ z ∈ B.morse t,
      g t = B.pq t * (B.radial t z).third) :
    ∃ c < 1, ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ c := by
  refine Secant.uniform_gap cont ?_ left right
  intro t ht
  let s : Segment := ⟨t,ht.1.le,ht.2.le⟩
  obtain ⟨x,hx,_,_,hg⟩ := (global_hls_uniqueness B A s).2
  exact (val s ht.1 ht.2 x (hx.symm ▸ mem_singleton x)).trans_lt hg

end Continuation


/-! ## The cut and compactness estimates -/

theorem positive_cut {n : ℕ} {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n : ℝ))
    {a b κ E : ℝ} (h₁ : 0 < a) (h₂ : 0 < b) (hk : 0 < κ)
    {I J : ℕ → ℝ} (hi : ∀ j, 0 ≤ I j) (hj : ∀ j, 0 ≤ J j)
    (flux : Tendsto (fun N => κ * ∑ j ∈ Finset.range (N+1),
      Secant.crossings a b (Riesz.a_j n α) I J j) atTop (𝓝 E)) :
    κ * a * I 0 ≤ E :=
  Secant.positive_cut h₁ h₂ hk (fun j => (Riesz.a_pos ha ho j).le)
    (by simp [Riesz.a_j]) hi hj flux

alias index_energy := Secant.index_energy
alias sublinear_split := Secant.sublinear_split
alias cut_barrier := Secant.cut_barrier

/-! ## Reading normalized uniqueness in physical variables -/

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Pair (n : ℕ) := (Space n → ℝ) × (Space n → ℝ)

structure Exponents (n : ℕ) where
  α : ℝ
  β : ℝ
  γ : ℝ
  p : ℝ
  r : ℝ
  admissible : Riesz.Critical n α β γ p r

namespace Exponents
variable {n : ℕ} (e : Exponents n)

def P := 1 / (e.p-1)
def Q := 1 / (e.r-1)
def a := (n : ℝ) / (e.P+1)
def b := (n : ℝ) / (e.Q+1)

def potential (β γ : ℝ) (g : Space n → ℝ) (x : Space n) : ℝ :=
  ‖x‖ ^ (-β) * ∫ y, riesz ((n : ℝ) - e.α) x y * ‖y‖ ^ (-γ) * g y

def solves (u : Pair n) : Prop :=
  (∀ᵐ x, 0 < u.1 x ∧ 0 < u.2 x) ∧
  MemLp u.1 (ENNReal.ofReal (e.P + 1)) volume ∧ MemLp u.2 (ENNReal.ofReal (e.Q + 1)) volume ∧
  u.1 =ᵐ[volume] e.potential e.β e.γ (fun x => u.2 x ^ e.Q) ∧
  u.2 =ᵐ[volume] e.potential e.γ e.β (fun x => u.1 x ^ e.P)

def unitPair (f : Pair n) : Prop :=
  MemLp f.1 (ENNReal.ofReal e.p) volume ∧ MemLp f.2 (ENNReal.ofReal e.r) volume ∧
  (∫ x, |f.1 x| ^ e.p) = 1 ∧ (∫ x, |f.2 x| ^ e.r) = 1

def pairing (f : Pair n) := ∫ x, f.1 x * e.potential e.β e.γ f.2 x

def extremal (f : Pair n) : Prop :=
  e.unitPair f ∧ (∀ᵐ x, 0 ≤ f.1 x ∧ 0 ≤ f.2 x) ∧
  ∀ g : Pair n, e.unitPair g → |e.pairing g| ≤ |e.pairing f|

/-- One common translation and scale for the two functions. The weighted
orbit fixes the origin. -/
def orbit (a b : ℝ) (u v : Pair n) : Prop :=
  ∃ ρ > (0 : ℝ), ∃ x₀ : Space n, (0 < e.β + e.γ → x₀ = 0) ∧
    (∀ᵐ x, v.1 x = ρ ^ a * u.1 (ρ • (x - x₀))) ∧
    (∀ᵐ x, v.2 x = ρ ^ b * u.2 (ρ • (x - x₀)))

theorem product : 1 < e.P * e.Q := sub_pos.mp (Riesz.steinWeiss e.admissible).product_pos

end Exponents

/-- Analytic normalization at the endpoint. The first two fields lift each
normalized profile. The last two express the usual centering/median and
Euler-Lagrange reductions, with neither fiber assumed to be a singleton. -/
structure Representatives {n : ℕ} (e : Exponents n) {Z : Type*} [TopologicalSpace Z]
    (B : Path Z) (morse : Pair n → Prop) where
  solution : Z → Pair n
  optimizer : Z → Pair n
  parameter : B.pq 1 = e.P * e.Q
  liftSol : ∀ z ∈ B.morse 1, e.solves (solution z) ∧ morse (solution z)
  liftOpt : ∀ z ∈ B.opt 1, e.extremal (optimizer z)
  centerSol : ∀ u, e.solves u → morse u →
    ∃ z ∈ B.morse 1, e.orbit e.a e.b (solution z) u
  centerOpt : ∀ f, e.extremal f →
    ∃ z ∈ B.opt 1, e.orbit (n / e.p) (n / e.r) (optimizer z) f

/-- Physical form of Theorem 1(ii,iii) and the orbit statement in 5(i).
The status of the analytic normalization is explicit in Representatives. -/
theorem physical_uniqueness {n : ℕ} {e : Exponents n} {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {B : Path Z} (A : Anchor B) {morse : Pair n → Prop}
    (R : Representatives e B morse) :
    ∃ x, e.solves (R.solution x) ∧ morse (R.solution x) ∧ e.extremal (R.optimizer x) ∧
      e.P * e.Q * (B.radial 1 x).second = 1 ∧ e.P * e.Q * (B.radial 1 x).third < 1 ∧
      (∀ u, e.solves u → morse u → e.orbit e.a e.b (R.solution x) u) ∧
      (∀ f, e.extremal f → e.orbit (n / e.p) (n / e.r) (R.optimizer x) f) := by
  obtain ⟨x,hm,ho,hs,hg⟩ := (global_hls_uniqueness B A 1).2
  have hx := R.liftSol x (by rw [hm]; exact mem_singleton x)
  rw [R.parameter] at hs hg
  refine ⟨x,hx.1,hx.2,R.liftOpt x (by rw [ho]; exact mem_singleton x),hs,hg,?_,?_⟩
  · intro u hu hv
    obtain ⟨z,hz,he⟩ := R.centerSol u hu hv
    rw [hm,mem_singleton_iff] at hz
    rwa [← hz]
  · intro f hf
    obtain ⟨z,hz,he⟩ := R.centerOpt f hf
    rw [ho,mem_singleton_iff] at hz
    rwa [← hz]

/-! ## Theorems 4–6. Quantitative consequences and re-exports -/

section Stability
open Stability

/-- The compactness input is qualitative. It suffices to know that a
sufficiently small deficit places the pair in the local neighborhood. -/
theorem global_mazur_bounds {ι : Type*} {d₂ deficit : ι → ℝ} {r k K R : ℝ}
    (hr : 0 < r) (hk : 0 < k) (hR : 0 < R)
    (d : ∀ i, d₂ i ∈ Icc (0 : ℝ) R) (upper : ∀ i, deficit i ≤ 1)
    (near : ∀ i, d₂ i ≤ r → k * d₂ i ≤ deficit i ∧ deficit i ≤ K * d₂ i)
    (compact : ∃ ε > 0, ∀ i, deficit i < ε → d₂ i ≤ r) :
    ∃ c > 0, ∃ C ≥ c, ∀ i, c * d₂ i ≤ deficit i ∧ deficit i ≤ C * d₂ i := by
  obtain ⟨ε,hε,he⟩ := compact
  let c := min k (ε/R)
  let C := max c (max K (1/r))
  refine ⟨c,lt_min hk (div_pos hε hR),C,le_max_left _ _,?_⟩
  intro i
  rcases le_or_gt (d₂ i) r with h | h
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (d i).1).trans (near i h).1,
      (near i h).2.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (d i).1)⟩
  · have nonneg : 0 ≤ c := (lt_min hk (div_pos hε hR)).le
    have h₁ : c * R ≤ ε := (le_div_iff₀ hR).mp (min_le_right _ _)
    have h₂ : 1 ≤ C * r := (div_le_iff₀ hr).mp
      ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(mul_le_mul_of_nonneg_left (d i).2 nonneg).trans
      (h₁.trans (le_of_not_gt fun ht => h.not_ge (he i ht))),
      (upper i).trans (h₂.trans (mul_le_mul_of_nonneg_left h.le
        (nonneg.trans (le_max_left _ _))))⟩

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {p r : ℝ}

def UnitLp (μ : Measure X) (p : ℝ) (f : X → E) : Prop :=
  MemLp f (ENNReal.ofReal p) μ ∧ moment μ p f = 1

def mazurCost (μ : Measure X) (p r : ℝ) (f g : X → E) (z : (X → E) × (X → E)) :=
  mazurDistSq μ p f z.1 + mazurDistSq μ r g z.2

def powerCost (μ : Measure X) (p r : ℝ) (f g : X → E) (z : (X → E) × (X → E)) :=
  powerNorm μ p (fun x => f x - z.1 x) ^ max 2 p +
  powerNorm μ r (fun x => g x - z.2 x) ^ max 2 r

/-- Theorem 4, Lᵖ × Lʳ bound. Transfer the two optimal powers to a common
orbit infimum, without assuming it is attained. -/
theorem sharp_hls_stability {f g : X → E} {O : Set ((X → E) × (X → E))}
    (hp : 1 < p) (hr : 1 < r) (hf : UnitLp μ p f) (hg : UnitLp μ r g)
    (ho : ∀ z ∈ O, UnitLp μ p z.1 ∧ UnitLp μ r z.2)
    {d₂ cost deficit c : ℝ} (hc : 0 < c) (lower : c*d₂ ≤ deficit)
    (hm : IsGLB (mazurCost μ p r f g '' O) d₂)
    (hl : IsGLB (powerCost μ p r f g '' O) cost) :
    0 < c / max (comparison 2 p) (comparison 2 r) ∧
      c / max (comparison 2 p) (comparison 2 r) * cost ≤ deficit := by
  let C := max (comparison 2 p) (comparison 2 r)
  have hC : 0 < C := (comparison_pos (by norm_num : (0 : ℝ) < 2)
    (zero_lt_one.trans hp)).trans_le (le_max_left _ _)
  have est : cost / C ≤ d₂ := by
    apply hm.2
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hu,hv⟩ := ho z hz
    have a := (mazur_two_sided hp hf.1 hu.1 hf.2 hu.2).1
    have b := (mazur_two_sided hr hg.1 hv.1 hg.2 hv.2).1
    have ha : 0 ≤ mazurDistSq μ p f z.1 := integral_nonneg fun _ => sq_nonneg _
    have hb : 0 ≤ mazurDistSq μ r g z.2 := integral_nonneg fun _ => sq_nonneg _
    rw [div_le_iff₀ hC, mul_comm, mazurCost, mul_add]
    exact (hl.1 (mem_image_of_mem _ hz)).trans
      (add_le_add (a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha))
        (b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)))
  refine ⟨div_pos hc hC, ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left est hc.le).trans lower

alias mazur_two_sided := HlsLean.Stability.mazur_two_sided
alias exact_local_constant := HlsLean.Stability.local_constant
alias exact_local_constant_real := HlsLean.Stability.local_constant_real
alias normal_spectral := HlsLean.Stability.normal_spectral
alias phase_alignment := HlsLean.Stability.phase_alignment
alias stein_weiss_stability := sharp_hls_stability
alias small_weight_polarization := HlsLean.Stability.polarization
alias high_dimension := HlsLean.Stability.high_dimension
alias low_dimension := HlsLean.Stability.low_dimension
alias low_near_zero := HlsLean.Stability.low_near_zero
alias joint_hessian := HlsLean.Stability.hessian_identity
alias positive_hessian := HlsLean.Stability.hessian_positive
alias strict_log_convexity := HlsLean.Stability.strict_log_convexity

end Stability

/-! ## Sublinear strip and compactness modulo normalization -/

section Sublinear
variable {Z : Type*} [TopologicalSpace Z]

/-- After the cut and tail estimates, assume convergence of the third
spectral value along a subsequence to its value on the classified boundary.
The uniform strip then follows by contradiction, without a rate of convergence. -/
theorem sublinear_strip [T2Space Z] (B : Path Z) (A : Anchor B) (q : Segment → ℝ)
    (edge : ∀ (s : ℕ → Segment) (z : ℕ → Z), (∀ i, z i ∈ B.sol (s i)) →
      (∀ i, q (s i) ≤ 1) → Tendsto (fun i => q (s i)) atTop (𝓝 1) →
      ∃ (t : Segment) (x : Z) (φ : ℕ → ℕ), x ∈ B.morse t ∧ StrictMono φ ∧
        Tendsto (fun i => B.pq (s (φ i)) * (B.radial (s (φ i)) (z (φ i))).third)
          atTop (𝓝 (B.pq t * (B.radial t x).third))) :
    ∃ ε > 0, ∀ t, 1 - ε < q t → q t ≤ 1 → B.sol t = B.opt t := by
  by_contra! hn
  have bad (i : ℕ) : ∃ t, 1 - 1 / ((i : ℝ) + 1) < q t ∧ q t ≤ 1 ∧
      ∃ x ∈ B.sol t, x ∉ B.opt t := by
    obtain ⟨t,ht,hq,he⟩ := hn (1 / ((i : ℝ) + 1)) (by positivity)
    exact ⟨t,ht,hq,not_subset.mp (fun h => he (Subset.antisymm h (B.euler t)))⟩
  choose s hq hq' hz using bad
  choose z hsol hne using hz
  have ht : Tendsto (fun i => q (s i)) atTop (𝓝 1) := by
    have l : Tendsto (fun i : ℕ => 1 - 1 / ((i : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun i => (hq i).le) hq'
  obtain ⟨t,x,φ,hx,_,lim⟩ := edge s z hsol hq' ht
  have gap := (B.radial t x).morse_gap (zero_lt_one.trans (B.hyperbola t)) hx.2
  obtain ⟨i,hm,_⟩ := (Secant.gap_from_limit lim gap
    (fun i => B.dilation (s (φ i)) _ (hsol (φ i)))).exists
  obtain ⟨_,a,b,_,_⟩ := (global_hls_uniqueness B A (s (φ i))).2
  exact hne (φ i) ((a.trans b.symm) ▸ (show z (φ i) ∈ B.morse (s (φ i)) from
    ⟨hsol (φ i),hm⟩))

/-- In any topology capturing the profiles, energies and operators, the
min-max cut estimate converts compact energy sublevels to subsequential
compactness for bounded index. -/
theorem bounded_index_compactness [FirstCountableTopology Z]
    {F : Set Z} {energy : Z → ℝ} {index : Z → ℕ} {W τ : ℝ}
    (hw : 0 ≤ W) (ht : 0 < τ) (ht' : τ < 1)
    (positive : ∀ x ∈ F, 0 < energy x ∧ 1 ≤ index x)
    (cut : ∀ x ∈ F, 1 - 4 * ((index x : ℝ)+1) * W / energy x ≤ τ ^ 2)
    (compact : ∀ R, IsCompact {x ∈ F | energy x ≤ R})
    {m : ℕ} {z : ℕ → Z} (sol : ∀ i, z i ∈ F) (bound : ∀ i, index (z i) ≤ m) :
    ∃ x ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 x) := by
  let C := 8 * W / (1 - τ ^ 2)
  have hp : 0 < 1 - τ^2 := by nlinarith
  have hc : 0 ≤ C := div_nonneg (by positivity) hp.le
  have sub (i : ℕ) : z i ∈ {x ∈ F | energy x ≤ C * m} := by
    obtain ⟨hs,hi⟩ := positive _ (sol i)
    have h : (1 - τ^2) * energy (z i) ≤ 4 * ((index (z i) : ℝ) + 1) * W :=
      (le_div_iff₀ hs).mp (by linarith [cut _ (sol i)])
    have hi' : (1 : ℝ) ≤ index (z i) := by exact_mod_cast hi
    refine ⟨sol i, le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (index (z i) : ℝ) ≤ m by exact_mod_cast bound i) hc)⟩
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right hi' hw]
  obtain ⟨x,hx,h⟩ := (compact (C*m)).tendsto_subseq sub
  exact ⟨x,hx.1,h⟩

end Sublinear

/-! ## Theorem 3(iii). Distributional testing and the Liouville step -/

section PDE
variable {n : ℕ}

def rieszPotential (α : ℝ) (g : Space n → ℝ) (x : Space n) : ℝ :=
  (Real.Gamma (((n : ℝ) - α)/2) /
    (2 ^ α * Real.pi ^ ((n : ℝ)/2) * Real.Gamma (α/2))) *
    ∫ y, riesz ((n : ℝ)-α) x y * g y

def Test (φ : Space n → ℝ) := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def Distributional (L : (Space n → ℝ) → Space n → ℝ) (u g : Space n → ℝ) :=
  ∀ φ, Test φ → (∫ x, u x * L φ x) = ∫ x, g x * φ x

/-- Analytic inputs for a single right-hand side. L is the fractional
Laplacian on test functions. The Fourier inversion and the homogeneous
Liouville theorem are separate hypotheses. -/
structure InverseData (L : (Space n → ℝ) → Space n → ℝ)
    (α q : ℝ) (g : Space n → ℝ) : Prop where
  mapping : MemLp (rieszPotential α g) (ENNReal.ofReal q) volume
  testing : ∀ u, MemLp u (ENNReal.ofReal q) volume →
    ∀ φ, Test φ → Integrable (fun x => u x * L φ x)
  inversion : Distributional L (rieszPotential α g) g
  liouville : ∀ w, MemLp w (ENNReal.ofReal q) volume →
    (∀ φ, Test φ → (∫ x, w x * L φ x) = 0) → w =ᵐ[volume] 0

theorem distributional_iff {L : (Space n → ℝ) → Space n → ℝ}
    {α q : ℝ} {u g : Space n → ℝ} (h : InverseData L α q g)
    (hu : MemLp u (ENNReal.ofReal q) volume) :
    Distributional L u g ↔ u =ᵐ[volume] rieszPotential α g := by
  constructor
  · intro he
    have zero := h.liouville _ (hu.sub h.mapping) (by
      intro φ hφ
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (h.testing u hu φ hφ) (h.testing _ h.mapping φ hφ),
        he φ hφ, h.inversion φ hφ, sub_self])
    exact zero.mono fun _ hx => sub_eq_zero.mp hx
  · intro he φ hφ
    exact (integral_congr_ae (he.mono fun _ hx => congrArg (· * _) hx)).trans
      (h.inversion φ hφ)

theorem lane_emden_equivalence {L : (Space n → ℝ) → Space n → ℝ}
    {α P Q : ℝ} {U V : Space n → ℝ}
    (hu : MemLp U (ENNReal.ofReal (P+1)) volume)
    (hv : MemLp V (ENNReal.ofReal (Q+1)) volume)
    (h₁ : InverseData L α (P+1) (fun x => V x ^ Q))
    (h₂ : InverseData L α (Q+1) (fun x => U x ^ P)) :
    (Distributional L U (fun x => V x ^ Q) ∧ Distributional L V (fun x => U x ^ P)) ↔
      U =ᵐ[volume] rieszPotential α (fun x => V x ^ Q) ∧
      V =ᵐ[volume] rieszPotential α (fun x => U x ^ P) :=
  and_congr (distributional_iff h₁ hu) (distributional_iff h₂ hv)

end PDE

/-! ## Smooth representatives and varying probability laws -/

/-- Theorem 6(i), gluing local charts on an arbitrary parameter domain.
No assumption of compatibility between the local charts is required. -/
theorem smooth_dependence {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set E}
    (B : E → Path Z) (A : ∀ t ∈ s, Anchor (B t)) (u : E → Z)
    (selected : ∀ t ∈ s, u t ∈ (B t).opt 1)
    (charts : ∀ t ∈ s, ∃ g : E → Z, ContDiffAt ℝ ∞ g t ∧
      ∀ᶠ y in 𝓝[s] t, g y ∈ (B y).morse 1) : ContDiffOn ℝ ∞ u s := by
  intro t ht
  obtain ⟨g,hg,hm⟩ := charts t ht
  refine hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hm,self_mem_nhdsWithin] with y hy hys
  obtain ⟨x,hx,ho,_⟩ := (global_hls_uniqueness (B y) (A y hys) 1).2
  have h := selected y hys
  rw [ho, mem_singleton_iff] at h
  rw [hx, mem_singleton_iff] at hy
  exact h.trans hy.symm

/-- Theorem 6(ii) along affine lines. The joint probability measure may
vary with the parameter. -/
theorem sharp_constant_log_convexity {X : Type*} [MeasurableSpace X]
    {I : Set ℝ} {C : ℝ → ℝ} (hi : Convex ℝ I)
    (hc : ContinuousOn (fun t => Real.log (C t)) I)
    (hd : ∀ t ∈ interior I, ∃ (π : Measure X) (Z H K : X → ℝ) (θ η : ℝ),
      IsProbabilityMeasure π ∧ Stability.Response π Z H K θ η ∧ Stability.Nonconstant π Z ∧
      deriv (deriv (fun u => Real.log (C u))) t =
        Stability.corr π (Stability.centered π Z) (Stability.score π Z H K θ η)) :
    StrictConvexOn ℝ I (fun t => Real.log (C t)) := by
  refine strictConvexOn_of_deriv2_pos hi hc ?_
  intro t ht
  obtain ⟨π,Z,H,K,θ,η,hπ,h,hn,he⟩ := hd t ht
  let _ := hπ
  exact (Stability.hessian_positive h hn).trans_eq he.symm

/-- The cut in unscaled coordinates. The factor γ₀ multiplies both
crossing rectangles. Convergence of the truncated flux is explicit. -/
theorem cylindrical_cut {n : ℕ} {α : ℝ} (hα : 0 < α) (ho : α < min 2 (n : ℝ))
    {a b γ₀ area : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ₀) (harea : 0 < area)
    {u v : ℝ → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    (P Q t : ℝ)
    (flux : let I := fun j : ℕ =>
              (∫ s in Iio t, Real.exp ((a+2*j)*s) * u s ^ P) *
              (∫ y in Ioi t, Real.exp (-(a+2*j)*y) * v y ^ Q)
            let J := fun j : ℕ =>
              (∫ s in Ioi t, Real.exp (-(b+2*j)*s) * u s ^ P) *
              (∫ y in Iio t, Real.exp ((b+2*j)*y) * v y ^ Q)
            Tendsto (fun N => γ₀ * area * ∑ j ∈ Finset.range (N+1),
              Secant.crossings a b (Riesz.a_j n α) I J j) atTop
              (𝓝 ((a * u t ^ (P+1) + γ₀ * b * v t ^ (Q+1)) / n))) :
    γ₀ * area * a * (∫ s in Iio t, Real.exp (a*s) * u s ^ P) *
      (∫ y in Ioi t, Real.exp (-a*y) * v y ^ Q) ≤
      (a * u t ^ (P+1) + γ₀ * b * v t ^ (Q+1)) / n := by
  dsimp only at flux
  have pos (f : ℝ → ℝ) (hf : ∀ x, 0 < f x) (c m : ℝ) (S : Set ℝ) :
      0 ≤ ∫ x in S, Real.exp (c*x) * f x ^ m :=
    integral_nonneg fun x => (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hf x) _)).le
  have h := positive_cut hα ho ha hb (mul_pos hγ harea)
    (fun j => mul_nonneg (pos u hu (a+2*j) P (Iio t)) (pos v hv (-(a+2*j)) Q (Ioi t)))
    (fun j => mul_nonneg (pos u hu (-(b+2*j)) P (Ioi t)) (pos v hv (b+2*j) Q (Iio t))) flux
  simpa only [Nat.cast_zero, mul_zero, add_zero, mul_assoc] using h

/-- At first contact divide the crossing inequality by M^(Q+1).
The leftover exponent is exactly PQ-1. -/
theorem contact_estimate {a K C C₃ C₄ P Q M J : ℝ}
    (ha : 0 < a) (hk : 0 < K) (hm : 0 < M)
    (future : (K/C-C₃) * M^Q ≤ J)
    (cut : a * M * J ≤ C₄ * (M^(Q+1) + (K*M^Q)^(P+1))) :
    a*(K/C-C₃) ≤ C₄ * (1 + K^(P+1) * M^(P*Q-1)) := by
  have h : (K*M^Q)^(P+1) = K^(P+1) * M^(P*Q-1) * M^(Q+1) := by
    rw [Real.mul_rpow hk.le (Real.rpow_nonneg hm.le _), ← Real.rpow_mul hm.le,
      mul_assoc, ← Real.rpow_add hm]
    ring_nf
  rw [h] at cut
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm (Q+1))
  calc
    _ = a * M * ((K/C-C₃)*M^Q) := by rw [Real.rpow_add_one hm.ne']; ring
    _ ≤ a * M * J := mul_le_mul_of_nonneg_left future (mul_pos ha hm).le
    _ ≤ _ := cut.trans_eq (by ring)

/-- The small-weight slope in Theorem 5, conditional on the overlap ODE.
For n ≥ 3 the infimum is approached at the origin and is not attained at
positive radius. In dimensions one and two it is strictly smaller. -/
theorem small_weight_dichotomy {n : ℕ} {h A : ℝ → ℝ} (d : Stability.Overlap n h A) :
    Tendsto (Stability.slopeQuotient h) (𝓝[>] 0) (𝓝 (Stability.loc n)) ∧
    ((3 ≤ n ∧ IsGLB (Stability.slopeQuotient h '' Ioi 0) (Stability.loc n) ∧
       ∀ u, 0 < u → Stability.loc n < Stability.slopeQuotient h u) ∨
     (n ≤ 2 ∧ sInf (Stability.slopeQuotient h '' Ioi 0) < Stability.loc n)) := by
  refine ⟨Stability.local_slope d, ?_⟩
  by_cases hn : 3 ≤ n
  · exact Or.inl ⟨hn,Stability.high_slope d hn⟩
  · have hn' : n ≤ 2 := by omega
    exact Or.inr ⟨hn',Stability.low_slope d hn'⟩

alias local_slope := HlsLean.Stability.local_slope
alias high_slope := HlsLean.Stability.high_slope
alias low_slope := HlsLean.Stability.low_slope
alias slope_compare := HlsLean.Stability.slope_compare
alias optimal_exponent := HlsLean.Stability.optimal_exponent
alias concentration_threshold := HlsLean.Stability.kappa_exact
alias phase_extrema := HlsLean.Stability.phase_extrema
alias phase_cost := HlsLean.Stability.phase_cost
alias phase_quantitative := HlsLean.Stability.phase_quantitative


/-- Theorem 5(ii), on the whole nonradial subspace. Here T is the
restriction of C† to the angular sectors, with codomain the nonradial
right space. Compactness produces a norm maximizer. Reflection of the
Gram equation gives an odd maximizer without assuming attainment on
a specified chamber or a uniform bound across harmonic degrees. -/
theorem weighted_nonradial_norm_gap {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P Q β γ : ℝ} (hp : 0 < P) (hq : 0 < Q) (hb : 0 ≤ β)
    (hg : 0 ≤ γ) (hs : 0 < β+γ)
    (T : F →L[ℝ] H) (hc : IsCompactOperator T) (R : E → H ≃ₗᵢ[ℝ] H)
    (twice : ∀ e v, R e (R e v) = v)
    (free : ∀ v, Radial R v → v = 0)
    (comm : ∀ e v, T ((T†) (R e v)) = R e (T ((T†) v)))
    (data : ∀ e, e ≠ 0 → ∀ v, R e v = -v →
      OddTest P Q β γ (‖v‖^2 / 2) (P*Q * (‖(T†) v‖^2 / 2))) :
    Real.sqrt (P*Q) * ‖T‖ < 1 := by
  by_cases ht : 0 < ‖T‖
  · obtain ⟨u,hu,he⟩ := Riesz.compact_max hc ht
    have notRad : ¬ Radial R u := by
      intro h
      rw [free _ h, norm_zero] at hu
      exact zero_ne_one hu
    unfold Radial at notRad
    push Not at notRad
    obtain ⟨e,he',hm⟩ := notRad
    let v := u - R e u
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hm))
    have ho : R e v = -v := by unfold v; rw [map_sub,twice,neg_sub]
    have eq : T ((T†) v) = ‖T‖^2 • v := by
      unfold v
      rw [map_sub,map_sub,comm,Riesz.gram_top ht hu he,map_smul,smul_sub]
    have sq : ‖(T†) v‖^2 = ‖T‖^2 * ‖v‖^2 := by
      rw [← real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_left,eq,
        real_inner_smul_right,real_inner_self_eq_norm_sq]
    have lt := (data e he' v ho).strict hp hq hb hg hs (half_pos (pow_pos hv 2))
    rw [sq, ← mul_div_assoc, ← mul_assoc] at lt
    have h : (Real.sqrt (P*Q) * ‖T‖)^2 < 1 := by
      rw [mul_pow,Real.sq_sqrt (mul_pos hp hq).le]
      apply lt_of_mul_lt_mul_right _ (half_pos (pow_pos hv 2)).le
      rw [one_mul, ← mul_div_assoc]
      exact lt
    nlinarith
  · rw [le_antisymm (le_of_not_gt ht) (norm_nonneg _), mul_zero]
    exact zero_lt_one


namespace Exponents
variable {n : ℕ} (e : Exponents n)

/-- The convex-power regime covers the entire unweighted hyperbola
once the fractional order reaches half the dimension. -/
theorem convex_of_half (hb : e.β = 0) (hg : e.γ = 0) (ha : (n:ℝ)/2 ≤ e.α) :
    1 ≤ e.P ∧ 1 ≤ e.Q := by
  have i := Riesz.steinWeiss e.admissible
  have s : e.a + e.b = n - e.α + e.β + e.γ := i.sum
  have a : 0 < e.a - e.β := i.A_pos
  have b : 0 < e.b - e.γ := i.B_pos
  have pa : 0 < e.P := i.P_pos
  have pb : 0 < e.Q := i.Q_pos
  have nn := (show (1:ℝ) ≤ n from e.admissible.dim)
  have h (m : ℝ) (hm : 0 < m) (hm' : (n:ℝ)/(m+1) < n/2) : 1 ≤ m := by
    have j := (div_lt_iff₀ (by positivity : 0 < m+1)).mp hm'
    by_contra! h'
    nlinarith [mul_lt_mul_of_pos_left h' (by linarith : (0:ℝ) < n)]
  exact ⟨h _ pa (show e.a < n/2 by linarith),h _ pb (show e.b < n/2 by linarith)⟩

def secantParameters (K : Secant.RadialKernel) (hp : 1 ≤ e.P) (hq : 1 ≤ e.Q) :
    Secant.Parameters :=
  ⟨K,e.P,e.Q,e.β,e.γ,e.a-e.β,e.b-e.γ,hp,hq,e.product,
    e.admissible.left,e.admissible.right,(Riesz.steinWeiss e.admissible).A_pos,
    (Riesz.steinWeiss e.admissible).B_pos⟩

/-- Realize a renormalized radial solution everywhere off its center.
This formulation allows changes on the singular point. -/
def radialAt (c : Space n) (u : Pair n) {π : Secant.Parameters} (z : Secant.Solution π) :=
  (0 < e.β + e.γ → c = 0) ∧
  ∀ x, x ≠ c → u.1 x = Secant.physical e.β z.X ‖x-c‖ ∧
    u.2 x = Secant.physical e.γ z.Y ‖x-c‖

/-- Restore the centers and physical exponents in the secant comparison.
For positive total weight the common translation necessarily vanishes. -/
theorem secant_orbit {K : Secant.RadialKernel} {hp : 1 ≤ e.P} {hq : 1 ≤ e.Q}
    {z w : Secant.Solution (e.secantParameters K hp hq)}
    {S : Secant.Spectrum z w} (A : SlidingInput S) (hc : FiniteCenter z w)
    {u v : Pair n} {c d : Space n} (hu : e.radialAt c u w) (hv : e.radialAt d v z) :
    e.orbit e.a e.b u v := by
  have hn : 0 < n := by exact_mod_cast (zero_lt_one.trans_le e.admissible.dim)
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ρ,hρ,H⟩ := all_solutions_dilation A hc
  simp only [secantParameters,sub_add_cancel] at H
  let x₀ := d - ρ⁻¹ • c
  have h (x : Space n) (hx : x ≠ d) :
      v.1 x = ρ ^ e.a * u.1 (ρ • (x - x₀)) ∧
      v.2 x = ρ ^ e.b * u.2 (ρ • (x - x₀)) := by
    have norm : ‖ρ • (x - x₀) - c‖ = ρ * ‖x-d‖ := by
      unfold x₀
      rw [sub_sub_eq_add_sub, add_sub_right_comm,smul_add,smul_inv_smul₀ hρ.ne',
        add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hρ.le]
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have ne : ρ • (x - x₀) ≠ c := sub_ne_zero.mp (norm_pos_iff.mp
      (norm.symm ▸ mul_pos hρ pos))
    obtain ⟨h₁,h₂⟩ := hu.2 _ ne
    obtain ⟨h₃,h₄⟩ := hv.2 _ hx
    rw [h₁,h₂,h₃,h₄,norm]
    exact H _ pos
  refine ⟨ρ,hρ,x₀,fun ht => by simp [x₀,hv.1 ht,hu.1 ht],?_,?_⟩
  · filter_upwards [volume.ae_ne d] with x hx using (h x hx).1
  · filter_upwards [volume.ae_ne d] with x hx using (h x hx).2

end Exponents


/-! ## Constructing the sliding spectrum from normalized operators -/

/-- A unit left Gram vector for a secant normalized by its ground state.
The multiplier g is the positive decreasing ground potential, including
the scalar needed to normalize f. The physical difference is d = g f. -/
structure SecantMode (D : RadialData) (p : ℝ) (d : Secant.Profile) where
  f : Riesz.L2 D.μ
  g : Secant.Profile
  unit : ‖f‖ = 1
  equation : f = p • D.C ((D.C†) f)
  ground : Secant.Decreasing g
  coordinate : ∀ᵐ x ∂D.μ, d x = g x * f x
  cont : ContinuousOn d (Ioi 0)

namespace SecantMode
variable {D : RadialData} {p : ℝ} {d : Secant.Profile} (M : SecantMode D p d)
include M

theorem norm_identity : p * ‖(D.C†) M.f‖^2 = 1 := by
  have h := congrArg (fun x => ⟪x,M.f⟫) M.equation
  rw [real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_right D.C,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, M.unit,one_pow] at h
  exact h.symm

theorem occurrence (hp : 0 < p) (hne : p ≠ 1) :
    p * D.second = 1 ∨ 1 ≤ p * D.third :=
  D.occurrence hp hne (norm_ne_zero_iff.mp (M.unit.trans_ne one_ne_zero)) M.equation

/-- Ground-state division is bounded near zero even for singular weights. -/
def second (hp : 0 < p) (hs : p * D.second = 1) : SecondInput D d := by
  have ne : p ≠ 1 := fun h => D.second_lt.ne (by simpa [h] using hs)
  refine ⟨M.f,Lp.memLp M.f,D.centered_eigen ne M.equation,?_,?_,?_⟩
  · rw [← Riesz.sq_norm,M.unit,one_pow]
  · have eq : (Lp.memLp M.f).toLp M.f = M.f := Lp.ext (Lp.memLp M.f).coeFn_toLp
    rw [eq]
    have sq : ‖(D.C†) M.f‖ ^ 2 = ‖D.T‖ ^ 2 :=
      mul_left_cancel₀ hp.ne' (M.norm_identity.trans hs.symm)
    nlinarith [norm_nonneg ((D.C†) M.f),norm_nonneg D.T]
  · have h₁ := M.ground.1 1 zero_lt_one
    refine ⟨(M.g 1)⁻¹,inv_pos.mpr h₁,?_⟩
    filter_upwards [M.coordinate,D.suppμ] with x he hx hl
    rw [he,abs_mul,abs_of_pos (M.ground.1 _ hx),← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((one_le_inv_mul₀ h₁).mpr (M.ground.2 hx (show (0:ℝ) < 1 from zero_lt_one) hl))

omit M in
private theorem extend_sign (D : RadialData) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ioi 0)) (hs : ∀ᵐ x ∂D.μ, 0 ≤ g x) :
    ∀ r > 0, 0 ≤ g r := by
  intro r hr
  by_contra! hn
  have cont : ContinuousAt g r := hc.continuousAt (isOpen_Ioi.mem_nhds hr)
  obtain ⟨b,hb,hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (cont.eventually (gt_mem_nhds hn)))
  have ne : (ae (D.μ.restrict (Ioo r b))).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (D.fullμ r b hr.le hb).ne')
  obtain ⟨x,hx,h⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae hs : ∀ᵐ x ∂D.μ.restrict (Ioo r b), 0 ≤ g x)).exists
  exact h.not_gt (hneg hx)

/-- The first mode has one sign, first almost everywhere by Perron
positivity and then everywhere on positive radii by continuity. -/
theorem first (hp : p = 1) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 ≤ d r * d s := by
  subst p
  let _ := D.probμ
  let _ := D.probν
  have eq : ‖(D.C†) M.f‖ = ‖D.C‖ := by
    rw [D.normalized]
    have h := M.norm_identity
    rw [one_mul] at h
    nlinarith [norm_nonneg ((D.C†) M.f)]
  rcases Riesz.left_sign D.reprC D.positive M.unit eq with h | h
  · have h' : ∀ᵐ x ∂D.μ, 0 ≤ d x := by
      filter_upwards [D.suppμ,M.coordinate,h] with x hx he hf
      rw [he]
      exact mul_nonneg (M.ground.1 x hx).le hf.le
    exact mul_nonneg (extend_sign D M.cont h' _ hr) (extend_sign D M.cont h' _ hs)
  · have h' : ∀ᵐ x ∂D.μ, 0 ≤ -d x := by
      filter_upwards [D.suppμ,M.coordinate,h,Lp.coeFn_neg M.f] with x hx he hf hn
      rw [hn,Pi.neg_apply] at hf
      rw [he,← mul_neg]
      exact mul_nonneg (M.ground.1 x hx).le hf.le
    have pos := extend_sign D M.cont.neg h'
    simpa only [Pi.neg_apply,neg_mul_neg] using mul_nonneg (pos _ hr) (pos _ hs)

end SecantMode


def RadialData.nextNorm (D : RadialData) :=
  ‖D.complement.orthogonalProjectionOnto ∘L D.T‖

section Operators
variable {π : Secant.Parameters} {z w : Secant.Solution π}

/-- Operator realizations of the secant and its transpose. The only limit
input is the two-profile singular value splitting. The sign of the first
mode, the location of eigenvalue one, and the strict bound on the limit
are consequences, not fields. -/
structure SecantOperators (z w : Secant.Solution π) where
  left : ℝ → RadialData
  right : ℝ → RadialData
  transpose : ∀ h, (right h).second = (left h).second
  s : ℝ → ℝ
  pos : ∀ h, 0 < s h
  c₁ : Continuous s
  c₂ : Continuous fun h => s h * ‖(left h).T‖
  c₃ : Continuous fun h => s h * (left h).nextNorm
  modeX : ∀ h, Secant.UnitPair z w h → SecantMode (left h) (s h ^ 2)
    (Secant.dilate π.A h w.X - z.X)
  modeY : ∀ h, Secant.UnitPair z w h → SecantMode (right h) (s h ^ 2)
    (Secant.dilate π.B h w.Y - z.Y)
  separated : ∃ D₀ D₁ : RadialData,
    Tendsto (fun h => s h * (left h).nextNorm) atTop (𝓝 (max ‖D₀.T‖ ‖D₁.T‖))

namespace SecantOperators
variable (A : SecantOperators z w)

def spectrum : Secant.Spectrum z w := by
  refine ⟨A.s,fun h => A.s h * ‖(A.left h).T‖,fun h => A.s h * (A.left h).nextNorm,
    A.c₁,A.c₂,A.c₃,?_,?_,?_⟩
  · intro h hu
    by_cases e : A.s h = 1
    · exact Or.inl e
    have hp := A.pos h
    have ne : A.s h ^ 2 ≠ 1 := by
      intro eq
      apply e
      nlinarith
    right
    rcases (A.modeX h hu).occurrence (sq_pos_of_pos hp) ne with hs | hs
    · left
      change A.s h ^ 2 * ‖(A.left h).T‖ ^ 2 = 1 at hs
      rw [← mul_pow] at hs
      nlinarith [mul_nonneg hp.le (norm_nonneg (A.left h).T)]
    · right
      change 1 ≤ A.s h ^ 2 * (A.left h).nextNorm ^ 2 at hs
      rw [← mul_pow] at hs
      have hn : 0 ≤ (A.left h).nextNorm := norm_nonneg ((A.left h).complement.orthogonalProjectionOnto ∘L (A.left h).T)
      nlinarith [mul_nonneg hp.le hn]
  · intro h hu he r hr t ht
    have hm := (A.modeX h hu).first (by rw [he,one_pow]) hr ht
    unfold Secant.leftVec Secant.vec
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hm
  · obtain ⟨D₀,D₁,h⟩ := A.separated
    have lt (D : RadialData) : ‖D.T‖ < 1 := by
      have hlt : ‖D.T‖^2 < 1 := D.second_lt
      nlinarith
    exact ⟨_,max_lt (lt D₀) (lt D₁),h⟩

def sliding : SlidingInput A.spectrum := by
  refine ⟨A.left,A.pos,?_,?_,?_⟩
  · intro h
    exact ⟨mul_nonneg (A.pos h).le (norm_nonneg _),
      mul_nonneg (A.pos h).le (norm_nonneg ((A.left h).complement.orthogonalProjectionOnto ∘L (A.left h).T))⟩
  · intro h _ _
    exact ⟨mul_pow _ _ _,mul_pow _ _ _⟩
  · intro h hu he
    change A.s h * ‖(A.left h).T‖ = 1 at he
    have hs : A.s h ^ 2 * (A.left h).second = 1 := by
      rw [RadialData.second,← mul_pow,he,one_pow]
    exact ⟨(A.modeX h hu).second (sq_pos_of_pos (A.pos h)) hs,
      A.right h,(A.modeY h hu).second (sq_pos_of_pos (A.pos h))
        (by rw [A.transpose]; exact hs)⟩

include A in
/-- Classification directly from the two operator families, including
the Morse index and strict radial gap of the original profile. -/
theorem classification (hc : FiniteCenter z w) (B : SecantOperators z z)
    (norm : B.s 0 ^ 2 = π.P * π.Q) :
    (∃ h, Secant.SameScale z w h) ∧ π.P * π.Q * (B.left 0).second = 1 ∧
      π.P * π.Q * (B.left 0).third < 1 :=
  all_solutions_classification A.sliding hc B.sliding norm

end SecantOperators
end Operators


/-- The initial fiber can be supplied directly by normalized secant
operators. No count or uniqueness statement is needed at the anchor. -/
def Anchor.of_operators {Z : Type*} [TopologicalSpace Z] {B : Path Z}
    (π : Secant.Parameters) (profiles : B.morse 0 → Secant.Solution π)
    (operators : ∀ x y, SecantOperators (profiles x) (profiles y))
    (centers : ∀ x y, FiniteCenter (profiles x) (profiles y))
    (normalization : ∀ x y h, Secant.SameScale (profiles x) (profiles y) h → x = y) :
    Anchor B :=
  ⟨π,profiles,fun x y => (operators x y).spectrum,fun x y => (operators x y).sliding,
    centers,normalization⟩

end HlsLean.Global

