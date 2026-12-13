import HlsLean.PureBareDefinitions
import HlsLean.Foundations.PureBareCoreEquiv
import HlsLean.Foundations.ConformalAndEndpointLimit
import HlsLean.Foundations.Theorem3iiStripCompletion
import HlsLean.Foundations.Theorem2FullSpectrum
import HlsLean.Foundations.LocalBianchiEgnell
import HlsLean.Foundations.HighOrderTwoSlotStability
import HlsLean.Foundations.PowerSharpnessAllOrders
import HlsLean.Foundations.HighOrderGlobalUniqueness
import HlsLean.Foundations.SmallWeightAndStrip
import HlsLean.Foundations.UnweightedCentering
import Lean.Util.CollectAxioms

/-!
# Boundary, endpoint, strip and stability results

The second input exponent is q. Approximation numbers start at index zero.
At the left endpoint we first fix the median, then normalize at the
origin. Stability identifies the limit on the optimizing orbit. All integral kernels are specified in
the statements, including the diagonal for the high-order kernel.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real HlsLean.PureBare
open scoped ENNReal NNReal InnerProductSpace InnerProduct ZeroAtInfty ContDiff

namespace HlsLean.PaperProps2

open PureBareCoreEquiv
open private morse_of_orbit from HlsLean.Foundations.BareSurfaceExtras

variable {n : ℕ}

/-- Remark 1. The raw supremum is defined even for inadmissible data.
At zero effective order its value is finite and every unit pair misses it. -/
theorem pure_rem_1_admissibility_necessity (n : ℕ) (α β γ p q : ℝ)
    (hn : 1 ≤ n) (ha : 0 < α) (han : α < n) (hp : 1 < p) (hq : 1 < q)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (bal : 1 / p + 1 / q = 1 + (α - β - γ) / (n : ℝ)) :
    let A := (n : ℝ) * (1 - 1 / p) - β
    let B := (n : ℝ) * (1 - 1 / q) - γ
    let δ := α - β - γ
    let S := ⨆ (f : RF n) (g : RF n) (_ : Measurable f) (_ : Measurable g)
        (_ : ∀ x, 0 ≤ f x) (_ : ∀ y, 0 ≤ g y)
        (_ : eLpNorm f (ENNReal.ofReal p) volume = 1)
        (_ : eLpNorm g (ENNReal.ofReal q) volume = 1),
      swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x)) (fun y => ENNReal.ofReal (g y))
    (A ≤ 0 ∨ B ≤ 0 → S = ⊤) ∧
    (δ < 0 → S = ⊤) ∧
    (0 < A → 0 < B → δ = 0 →
      0 < S ∧ S < ⊤ ∧
      (∀ z : X n, ‖z‖ = 1 → S = ∫⁻ y : X n, ‖y‖ₑ ^ (B - n) * ‖z - y‖ₑ ^ (-(n - α))) ∧
      ∀ f g : RF n,
        AEMeasurable f volume → AEMeasurable g volume →
        (∀ᵐ x, 0 ≤ f x) → (∀ᵐ y, 0 ≤ g y) →
        eLpNorm f (ENNReal.ofReal p) volume = 1 → eLpNorm g (ENNReal.ofReal q) volume = 1 →
        swFunctionalENNReal n α β γ (fun x => ENNReal.ofReal (f x))
          (fun y => ENNReal.ofReal (g y)) < S) := by
  intro A B δ S
  have bad : A ≤ 0 ∨ B ≤ 0 → S = ⊤ :=
    Thm2Spec.bare_boundary_divergence_A_or_B_nonpos n α β γ p q hn ha han hp hq hb hg bal
  refine ⟨bad, ?_, Thm2Spec.bare_boundary_unattained_delta_zero n α β γ p q
    hn ha han hp hq hb hg bal⟩
  intro hd
  by_cases h : A ≤ 0 ∨ B ≤ 0
  · exact bad h
  exact Thm2Spec.bare_boundary_divergence_delta_neg n α β γ p q hn ha han hp hq hb hg bal
    (lt_of_not_ge fun hA => h (.inl hA)) (lt_of_not_ge fun hB => h (.inr hB)) hd

open private normalized_iff selected_source from HlsLean.Foundations.SmallWeightAndStrip
open private selected_physical exponent_at_edge source_inj from HlsLean.Foundations.ConformalAndEndpointLimit

open EdgeExtraction in
private theorem rows_cylinder {α : ℝ} (ho : α < 2) (e : BareExponents n)
    (he : AtOrder α e) (x : Cyl) (hx : SmallWeightAndStrip.normalized (toBare e) x) :
    ∃ z : Cylinder n α (area n), z.P = e.P ∧ 0 < z.U ∧
      Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 z.U) ∧
      ∀ t, z.w t = exp (-e.a*t) *
        (x.1 (t + SmallWeightAndStrip.edgeShift (toBare e) z.U) /
          SmallWeightAndStrip.edgeScale (toBare e)) := by
  rcases he with ⟨rfl, b, g⟩
  have r := (normalized_iff (e := toBare e) ⟨b,g⟩ ho).mp hx
  let z := (physical_params (toBare e).toGlobal b g ho).cylinder
    (rows_of_fiber r (decreasing (toBare e).toGlobal b g x r))
  have ea : z.a = e.a := by
    change e.a - e.β = e.a
    rw [b, sub_zero]
  have ec : z.c = SmallWeightAndStrip.edgeScale (toBare e) := by
    rw [Cylinder.c, Cylinder.ε, ea]
    rfl
  have es : z.shift = SmallWeightAndStrip.edgeShift (toBare e) z.U := by
    rw [Cylinder.shift, ec, ea]
    rfl
  refine ⟨z, rfl, z.pU, ?_, fun t => ?_⟩
  · have origin := z.origin
    rw [ea] at origin
    exact origin
  · change exp (-z.a*t) * (x.1 (t + z.shift) / z.c) = _
    rw [ea,es,ec]

open private Data Data.mk Conv Conv.mk Conv.p Conv.q Conv.a Conv.b Conv.cost Conv.hit
  Data.cost Data.st Data.hit Data.R Fits valley_fixed fixed_travel hit_lower
  from HlsLean.Foundations.Theorem3iiStripCompletion

set_option maxHeartbeats 3000000 in
/-- A compact family has common constants in the sublevel dichotomy.
The level tends to zero only after both multiplicative constants have
been fixed. In particular, the exclusion in each alternative is uniform. -/
private theorem uniform_windows {I : Type} (d : I → Data n)
    (seq : ∀ f : ℕ → I, ∃ (φ : ℕ → ℕ) (i : I), StrictMono φ ∧ Conv (d ∘ f ∘ φ) (d i))
    (e : I → BareExponents n) (st : ∀ i, EdgeExtraction.Strip n (e i).α (e i).a (e i).b
        (area n) (e i).P (e i).Q)
    (pc : ∀ i, Data.R (d i) = (e i).b / (e i).a)
    (lim : ∀ (f : ℕ → I) (i : I), Conv (d ∘ f) (d i) →
      Tendsto (fun k => (e (f k)).a) atTop (𝓝 (e i).a) ∧
      Tendsto (fun k => (e (f k)).b) atTop (𝓝 (e i).b) ∧
      Tendsto (fun k => (e (f k)).P) atTop (𝓝 (e i).P) ∧
      Tendsto (fun k => (e (f k)).Q) atTop (𝓝 (e i).Q)) :
    ∃ C > 0, ∃ K > 1, ∃ D > 1, ∃ δ > 0, ∀ i,
      Data.cost (d i) ≤ C ∧ δ < Data.hit (d i) ∧
      K / (area n / n * area n ^ (e i).Q) ≤ D ∧ C * (1+(e i).a/2) / area n ≤ D ∧
      Fits (e i).a (e i).P (e i).Q (Data.R (d i)) C K δ := by
  have bound (v : I → ℝ)
      (l : ∀ (f : ℕ → I) (i : I), Conv (d ∘ f) (d i) →
        Tendsto (fun k => v (f k)) atTop (𝓝 (v i))) : ∃ C > 1, ∀ i, v i < C := by
    by_contra! h
    choose f hf using fun j : ℕ => h ((j:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    obtain ⟨φ,i,m,a⟩ := seq f
    have high : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp m.tendsto_atTop
    obtain ⟨j,u,w⟩ := (((l (f ∘ φ) i a).eventually (gt_mem_nhds (lt_add_one _))).and
      (high.eventually (eventually_ge_atTop (v i)))).exists
    change v (f (φ j)) < v i + 1 at u
    linarith [hf (φ j)]
  obtain ⟨C,hC,cap⟩ := bound (fun i => Data.cost (d i)) (fun _ _ v => Conv.cost v)
  have c := zero_lt_one.trans hC
  obtain ⟨K,hK,bK⟩ := bound
      (fun i => max (4 * LeftEdge.valleyConstant C (e i).Q) (2 / (e i).a)) (by
    intro f i v
    obtain ⟨a,_,_,q⟩ := lim f i v
    have x := (tendsto_const_nhds (x := 2*C)).rpow q (Or.inl (by positivity))
    have y := (tendsto_const_nhds (x := 2*C)).rpow (q.add_const 1) (Or.inl (by positivity))
    exact (((((y.const_add 1).const_mul C).add x).const_mul C).const_mul 4).max
      (tendsto_const_nhds.div a (st i).ha.ne'))
  have k := zero_lt_one.trans hK
  obtain ⟨D,hD,bD⟩ := bound
      (fun i => max (K / (area n / n * area n ^ (e i).Q))
        (C * (1+(e i).a/2) / area n)) (by
    intro f i v
    obtain ⟨a,_,_,q⟩ := lim f i v
    have r := (tendsto_const_nhds (x := area n)).rpow q (Or.inl (st i).hw.ne')
    exact (tendsto_const_nhds.div (r.const_mul (area n / n))
      (mul_pos (st i).coeff (rpow_pos_of_pos (st i).hw _)).ne').max
        ((((a.div_const 2).const_add 1).const_mul C).div_const _))
  refine ⟨C,c,K,hK,D,hD,?_⟩
  by_contra! no
  let r := fun j : ℕ => 1 / ((j:ℝ)+1)
  have pos (j) : 0 < r j := by unfold r; positivity
  choose f bad using fun j => no (r j) (pos j)
  obtain ⟨φ,i,m,v⟩ := seq f
  let g := f ∘ φ
  obtain ⟨A,B,P,Q⟩ := lim g i v
  have z : Tendsto (r ∘ φ) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop
  have rh : Tendsto (fun j => Data.R (d (g j))) atTop (𝓝 (Data.R (d i))) := by
    simp_rw [pc]
    exact B.div A (st i).ha.ne'
  have rq : 1 < Data.R (d i) * (e i).Q := by
    rw [pc,div_mul_eq_mul_div,lt_div_iff₀ (st i).ha,one_mul]
    exact (st i).ba
  have X := z.rpow ((rh.mul Q).sub_const 1) (Or.inr (sub_pos.mpr rq))
  have Z := z.rpow ((P.mul Q).sub_const 1) (Or.inr (sub_pos.mpr (st i).pq))
  rw [Real.zero_rpow (sub_pos.mpr rq).ne'] at X
  rw [Real.zero_rpow (sub_pos.mpr (st i).pq).ne'] at Z
  have U := (tendsto_const_nhds (x := 2*C)).rpow Q (Or.inl (by positivity))
  have Y := (tendsto_const_nhds (x := 2*C)).rpow (Q.add_const 1) (Or.inl (by positivity))
  have lim₁ := (((((Y.const_add 1).const_mul C).add U).const_mul C).const_mul 4).mul X
  have lim₂ := ((tendsto_const_nhds (x := K)).rpow (Q.const_add 1) (Or.inl k.ne')).mul Z
  have lim₃ := (((A.const_add 2).mul_const C).mul U).mul
    ((((tendsto_const_nhds (x := K)).rpow Q (Or.inl k.ne')).mul Z).add X)
  simp only [mul_zero,add_zero] at lim₁ lim₂ lim₃
  have peak : 0 < Data.hit (d i) := by
    unfold Data.hit
    exact half_pos (rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (integral_nonneg fun _ => norm_nonneg _)) _)
  obtain ⟨j,h,a,b,l⟩ := ((z.eventually_lt (Conv.hit v) peak).and
    ((lim₁.eventually (gt_mem_nhds zero_lt_one)).and
    ((lim₂.eventually (gt_mem_nhds zero_lt_one)).and (lim₃.eventually_lt A (st i).ha)))).exists
  have t := max_lt_iff.mp (bD (g j))
  have w := max_lt_iff.mp (bK (g j))
  exact bad (φ j) (cap (g j)).le h t.1.le t.2.le ⟨w.1.le,w.2.le,a,b,l⟩

set_option maxHeartbeats 9500000 in
/-- Lemmas 4–6 and Proposition 9. The cut applies to regular positive
profiles with arbitrary positive coefficient. In the sublinear range the
alternatives on a connected sublevel and the lower bound between hits are
uniform over the solutions. The endpoint clauses give uniqueness among
stable profiles, the uniform gap and the full left limit in both topologies. -/
theorem pure_lem_4_5_6_and_prop_9_left_edge {α : ℝ} (ha : 0 < α) (ho : α < min 2 (n:ℝ)) :
    let V : Type := EuclideanSpace ℝ (Fin n)
    let H : Type := Lp ℝ 2 (volume : Measure ℝ)
    let Y : Type := C₀(ℝ,ℝ) × C₀(ℝ,ℝ)
    let areaN := (volume : Measure V).toSphere.real univ
    let lam := (n:ℝ)-α
    let q := α/lam
    let Ω := fun (a r s : ℝ) => s ^ (-((n:ℝ)-a)) *
      ∑' j : ℕ, ((ascPochhammer ℝ j).eval (((n:ℝ)-a)/2) *
        (ascPochhammer ℝ j).eval (1-a/2)) /
        ((ascPochhammer ℝ j).eval ((n:ℝ)/2) * (j.factorial:ℝ)) * (r/s)^(2*j)
    let lag := fun (a b c z : ℝ) => if z = 0 then 0 else
      exp (-b * max z 0 - c * max (-z) 0) * Ω a (exp (-|z|)) 1
    let K := fun (e : BareExponents n) z => areaN * lag e.α e.b e.a z
    let U := fun (b : ℝ) (w : C₀(ℝ,ℝ)) (y : V) => exp (-(b * log ‖y‖)) * w (log ‖y‖)
    let pair := fun (e : BareExponents n) (x : Y) =>
      let J := ∫ y, U e.a x.1 y ^ (e.P+1)
      (fun y => J ^ (-(1/e.p)) * U e.a x.1 y ^ e.P,
       fun y => J ^ (-(1/e.q)) * U e.b x.2 y ^ e.Q)
    let sv := fun (T : H →L[ℝ] H) (j : ℕ) =>
      ⨅ R : {R : H →L[ℝ] H // R.rank ≤ j}, ‖T - R.val‖₊
    let rows := fun (e : BareExponents n) (x : Y) =>
      (∀ t, 0 < x.1 t) ∧ (∀ t, 0 < x.2 t) ∧
      (∫ t, Real.sign t * x.1 t ^ (e.P+1)) = 0 ∧
      (∀ t, x.1 t = ∫ z, K e z * x.2 (t-z) ^ e.Q) ∧
      (∀ t, x.2 t = ∫ z, K e z * x.1 (t+z) ^ e.P)
    let action := fun (e : BareExponents n) (x : Y) (T : H →L[ℝ] H) =>
      ∀ w : H, ∀ᵐ t, Integrable (fun s => x.1 t ^ ((e.P-1)/2) *
        K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s) ∧
        T w t = ∫ s, x.1 t ^ ((e.P-1)/2) * K e (t-s) * x.2 s ^ ((e.Q-1)/2) * w s
    let regular := fun (e : BareExponents n) (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      rows e x ∧ 0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧
        action e x T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let finiteData := fun (e : BareExponents n) (L R : V → ℝ)
        (x : Y) (u : ℝ) (T : H →L[ℝ] H) =>
      (rows e x ∧ IsBareExtremal e (pair e x).1 (pair e x).2 ∧
        SameNormalizedOrbit e (pair e x).1 (pair e x).2 L R) ∧
      0 < u ∧ Tendsto (fun t => exp (-e.a*t) * x.1 t) atBot (𝓝 u) ∧ action e x T ∧
      e.P*e.Q*(sv T 1 : ℝ)^2 = 1 ∧ e.P*e.Q*(sv T 2 : ℝ)^2 < 1
    let src := fun (f : ℝ → ℝ) (x : V) => if ‖x‖ = 0 then 1 else f (log ‖x‖)
    let w := fun (e : BareExponents n) (x : Y) (u : ℝ) =>
      let c := (e.a*(e.Q+1)/areaN) ^ (1 / (e.P*e.Q-1))
      fun t => exp (-e.a*t) * (x.1 (t + log (c / u) / e.a) / c)
    let W := fun (e : BareExponents n) (x : Y) (u : ℝ) => src (fun t => w e x u t ^ e.P)
    let persists := fun (E : ℕ → BareExponents n) (f : ℝ → ℝ) =>
      ∀ y : V, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), regular (E i) x u T ∧
          dist (W (E i) x u y) (src f y) < ε
    let k := lag α lam 0
    let ρ := fun (f : ℝ → ℝ) t => exp ((n:ℝ)*t) * (areaN * f t)
    let B := fun (f : ℝ → ℝ) (t : ℝ) => ∫ z, k z * ρ f (t+z)
    let μ := fun f => (volume.withDensity (fun t => ENNReal.ofReal (ρ f t))).map Real.exp
    let η := fun f => (volume.withDensity (fun t => ENNReal.ofReal (B f t ^ (q+1)))).map Real.exp
    let Op := fun (f : ℝ → ℝ) => Lp ℝ 2 (η f) →L[ℝ] Lp ℝ 2 (μ f)
    let second := fun f (M : Op f) =>
      ⨅ R : {R : Op f // R.rank ≤ (↑(1:ℕ) : Cardinal)}, ‖M - R.val‖₊
    let A := fun f (r s : ℝ) => (if r < s then Ω α r s else Ω α s r) /
      (exp (-lam * log s) * B f (log s))
    let acts := fun f (M : Op f) =>
      (∀ w, (∫ r, M w r ∂μ f) = 0) ∧
      ∀ w : Lp ℝ 2 (η f), (∃ b C : ℝ, ∀ᵐ y ∂η f, ‖w y‖ ≤ C ∧ (y ∉ Iio b → w y = 0)) →
        ∃ c : ℝ, M w =ᵐ[μ f] fun r =>
          √((n:ℝ)*(q+1)*q) * (∫ y, A f r y * w y ∂η f) - c
    let equation := fun f =>
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * src f z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (src f x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y)
    let stable := fun f =>
      src f 0 = 1 ∧ (∀ y, 0 < src f y) ∧
      (∀ x y, ‖x‖ ≤ ‖y‖ → src f y ≤ src f x) ∧ Integrable (src f) ∧
      equation f ∧ ∃ M : Op f, acts f M ∧ ‖M‖ ≤ 1
    let limit := fun f (M : Op f) => stable f ∧ (∫ y, src f y) = 1 ∧ ContDiff ℝ 1 f ∧
      IsProbabilityMeasure (μ f) ∧ acts f M ∧ ‖M‖ = 1 ∧ IsCompactOperator M ∧
      (second f M : ℝ)^2 < 1 ∧
      (∀ t, log (f t) = (n:ℝ)*(q+1) *
        (-(∫ s in Iio t, B f s ^ q) + ∫ z, (k z - (if z < 0 then 1 else 0)) * B f (t-z) ^ q)) ∧
      Continuous (src f)
    let conv := fun (X : ℕ → V → ℝ) (g : ℕ → ℝ) (f : ℝ → ℝ) (M : Op f) =>
      TendstoLocallyUniformly X (src f) atTop ∧
      Tendsto (fun j => eLpNorm (X j - src f) 1 volume) atTop (𝓝 0) ∧
      Tendsto g atTop (𝓝 ((second f M : ℝ)^2))
    let result := fun f (M : Op f) (D : ℕ → BareExponents n) (L R : ℕ → V → ℝ) =>
      ∃ (x : ℕ → Y) (u : ℕ → ℝ) (T : ℕ → H →L[ℝ] H),
        (∀ i, finiteData (D i) (L i) (R i) (x i) (u i) (T i)) ∧
        let X := fun i => W (D i) (x i) (u i)
        let g := fun i => (D i).P*(D i).Q*(sv (T i) 2 : ℝ)^2
        conv X g f M ∧ (∀ k, persists D k ↔ k = f) ∧
        ∃ (φ : ℕ → ℕ) (A : ℕ → Op f), StrictMono φ ∧
          (∀ j, g (φ j) = (second f (A j) : ℝ)^2) ∧ Tendsto A atTop (𝓝 M)
    let prof := fun (p : ℝ) (u : ℝ → ℝ) =>
      (∀ t, 0 < u t) ∧ Differentiable ℝ u ∧ Tendsto u atBot (𝓝 0) ∧
      (∃ C, ∀ x, ‖u x‖ ≤ C) ∧
      let h := fun t => u t ^ p
      Integrable h ∧ Differentiable ℝ h ∧ Integrable (deriv h) ∧ Tendsto h atBot (𝓝 0)
    let solves := fun (e : BareExponents n) (d : ℝ) (u v : ℝ → ℝ) =>
      prof e.P u ∧ prof e.Q v ∧
      (∀ t, u t = d * areaN * ∫ s, lag e.α e.b e.a (t-s) * v s ^ e.Q) ∧
      (∀ t, v t = areaN * ∫ s, lag e.α e.a e.b (t-s) * u s ^ e.P)
    let dec := fun (a : ℝ) (u : ℝ → ℝ) => ∀ t s, t < s → u s ≤ exp (a*(s-t)) * u t
    (∀ e : BareExponents n, AtOrder α e →
      ∀ d > 0, ∀ u v, solves e d u v → ∀ t : ℝ,
        d * areaN * e.a * (∫ s in Iio t, exp (e.a*s) * u s ^ e.P) *
          (∫ y in Ioi t, exp (-e.a*y) * v y ^ e.Q) ≤
          (e.a * u t ^ (e.P+1) + d * e.b * v t ^ (e.Q+1)) / n) ∧
    (∀ S : Set (BareExponents n), IsCompact ((fun e => (e.α,e.P,e.Q)) '' S) →
      (∀ e ∈ S, IsUnweightedSymmetric e ∧ e.α < 2 ∧ e.Q ≤ 1) →
      ∃ C > 0, ∃ K > 1, ∃ D > 1, ∃ δ > 0, ∀ e ∈ S,
        ∀ u v, solves e 1 u v → dec e.a u → dec e.b v →
        let L := fun t => exp (-e.a*t) * ∫ s in Iio t, exp (e.a*s) * u s ^ e.P
        let N := fun t => exp (e.a*t) * ∫ s in Ioi t, exp (-e.a*s) * v s ^ e.Q
        (∃ t, δ < u t) ∧
        (∀ t, areaN * L t ≤ v t ∧ areaN * N t ≤ u t ∧
          L t * N t ≤ C * (u t ^ (e.P+1) + v t ^ (e.Q+1)) ∧
          v t ≤ C * (L t + u t ^ (e.b/e.a)) ∧ u t ≤ C * (N t + v t ^ e.Q) ∧
          HasDerivAt L (u t ^ e.P - e.a * L t) t ∧ HasDerivAt N (e.a * N t - v t ^ e.Q) t) ∧
        (∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ δ) →
          (∀ t ∈ S, u t ≤ K * L t ^ e.Q ∧ K * u t ^ e.P < L t ∧
            deriv L t ≤ -(e.a/2) * L t) ∨
          (∀ t ∈ S, L t ≤ K * u t ^ e.P ∧ K * L t ^ e.Q < u t ∧
            e.a/2 * N t ≤ deriv N t)) ∧
        (∀ S : Set ℝ, IsPreconnected S → (∀ t ∈ S, u t ≤ δ) →
          (∀ x ∈ S, ∀ y ∈ S, x ≤ y → u y ≤ D * exp (-(e.a*e.Q/2)*(y-x)) * u x) ∨
          (∀ x ∈ S, ∀ y ∈ S, x ≤ y → u x ≤ D * exp (-(e.a/2)*(y-x)) * u y)) ∧
        ∀ x y t, δ ≤ u x → δ ≤ u y → t ∈ Icc x y → δ/D ≤ u t) ∧
    (∀ (E : ℕ → BareExponents n) (x : ℕ → Y), (∀ i, AtOrder α (E i)) →
      (∀ i, rows (E i) (x i)) → Tendsto (fun i => (E i).a - (E i).β) atTop (𝓝 0) →
      ∃ u : ℕ → ℝ, (∀ i, 0 < u i ∧
        Tendsto (fun t => exp (-(E i).a*t) * (x i).1 t) atBot (𝓝 (u i))) ∧
      (∃ C > 0, ∃ δ > 0, ∀ᶠ i in atTop, ∀ t,
        let r := w (E i) (x i) (u i) t
        0 < r ∧ r ≤ 1 ∧ exp ((n:ℝ)*t) * (areaN * r ^ (E i).P) / r ≤
          C * exp ((n:ℝ) * min t 0 - δ * max t 0)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ,
        let X := fun j => W (E (φ j)) (x (φ j)) (u (φ j))
        Continuous (src f) ∧ src f 0 = 1 ∧ (∀ y, 0 < src f y) ∧
        (∀ y z, ‖y‖ ≤ ‖z‖ → src f z ≤ src f y) ∧ Integrable (src f) ∧
        (∫ y, src f y) = 1 ∧ (∀ j, Integrable (X j)) ∧
        TendstoLocallyUniformly X (src f) atTop ∧
        Tendsto (fun j => eLpNorm (X j - src f) 1 volume) atTop (𝓝 0) ∧
        equation f ∧ ContDiff ℝ 1 f ∧
        (∃ c > 0, Tendsto (fun t => exp ((n:ℝ)*(q+1)*t) * f t) atTop (𝓝 c)) ∧
        ∃ M : Op f, acts f M ∧ IsCompactOperator M ∧
          (∀ N : Op f, acts f N → N = M) ∧ (0 < ‖M‖ → (second f M : ℝ) < ‖M‖)) ∧
    (∃ b < (1:ℝ), ∀ e : BareExponents n, e.α = α → IsUnweightedSymmetric e →
      ∀ F G : V → ℝ, IsBareExtremal e F G →
      ∃ (x : Y) (u : ℝ) (T : H →L[ℝ] H), finiteData e F G x u T ∧ e.P*e.Q*(sv T 2 : ℝ)^2 ≤ b ∧
        ∀ (y : Y) v S, regular e y v S → x = y ∧ u = v ∧ T = S) ∧
    ∃ (f : ℝ → ℝ) (M : Op f), limit f M ∧
    (∀ N : Op f, acts f N → N = M) ∧
    (∀ x y : V, ‖x‖ < ‖y‖ → src f y < src f x) ∧
    (∀ k, stable k → k = f) ∧
    (∀ F : V → ℝ, F 0 = 1 → (∀ x, 0 < F x) →
      (∀ x y, ‖x‖ ≤ ‖y‖ → F y ≤ F x) → Integrable F →
      (let Z := fun y => ∫ z, ‖y-z‖ ^ (-lam) * F z
       ∀ x, let Hx := fun y => (‖x-y‖ ^ (-lam) - ‖y‖ ^ (-lam)) * (Z y)^q
            Integrable Hx ∧ log (F x) = ((n:ℝ)*(q+1)/areaN) * ∫ y, Hx y) →
      ∀ v : V, ‖v‖ = 1 →
        (let r := fun t : ℝ => F (exp t • v)
         ∃ N : Op r, acts r N ∧ ‖N‖ ≤ 1) → F = src f) ∧
    ∀ (E : ℕ → BareExponents n) (F G : ℕ → V → ℝ),
    (∀ i, IsBareExtremal (E i) (F i) (G i)) → (∀ i, (E i).α = α) →
    (∀ i, IsUnweightedSymmetric (E i)) →
    Tendsto (fun i => (E i).a - (E i).β) atTop (𝓝 0) → result f M E F G := by
  intro V H Y areaN lam q Ω lag K U pair sv rows action regular finiteData src w W persists
    k ρ B μ η Op second A acts equation stable limit conv result prof solves dec
  obtain ⟨⟨b, hb, bound⟩, _, _, _, f, M, hM, unique, decreasing,
      stableUnique, physicalUnique, edges⟩ := ConformalEndpoint.bare_endpoint_both_edges ha ho
  have build {p : ℝ} {u : ℝ → ℝ} (hp : 0 < p) (h : prof p u) : LeftEdge.Profile p u :=
    ⟨hp, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      ⟨fun t => rpow_nonneg (h.1 t).le _, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩⟩
  refine ⟨?_, ?_, ?_, ⟨b, hb, fun e => bound (toBare e)⟩, f, M, hM, unique,
    decreasing, stableUnique, physicalUnique, ?_⟩
  · rintro e ⟨rfl, _⟩ d hd u v ⟨hu,hv,huv,hvu⟩
    exact LeftEdge.cut_of_integral ha ho
      (div_pos e.dim_pos (add_pos e.P_pos one_pos)) (div_pos e.dim_pos (add_pos e.Q_pos one_pos))
      hd (SmallWeightAndStrip.area_pos e.hn) (build e.P_pos hu) (build e.Q_pos hv)
      (div_mul_cancel₀ _ (add_pos e.P_pos one_pos).ne')
      (div_mul_cancel₀ _ (add_pos e.Q_pos one_pos).ne') huv hvu
  · intro S hc allowed
    let e : S → BareExponents n := Subtype.val
    let d : S → Data n := fun i => Data.mk (toBare i.val)
      (allowed i.val i.property).1 (allowed i.val i.property).2.1 (allowed i.val i.property).2.2
    have seq (a : ℕ → S) : ∃ (φ : ℕ → ℕ) (i : S), StrictMono φ ∧ Conv (d ∘ a ∘ φ) (d i) := by
      obtain ⟨_,⟨z,hz,rfl⟩,φ,m,l⟩ := hc.tendsto_subseq (x := fun j =>
        ((e (a j)).α,(e (a j)).P,(e (a j)).Q)) (fun j => ⟨e (a j),(a j).property,rfl⟩)
      exact ⟨φ,⟨z,hz⟩,m,Conv.mk l.fst_nhds l.snd_nhds.fst_nhds l.snd_nhds.snd_nhds⟩
    obtain ⟨C,c,k,pk,D,pD,δ,pδ,all⟩ := uniform_windows d seq e (fun i => Data.st (d i))
      (fun _ => rfl) (fun _ _ l => ⟨Conv.a l,Conv.b l,Conv.p l,Conv.q l⟩)
    refine ⟨C,c,k,pk,D,pD,δ,pδ,?_⟩
    rintro t ht u v ⟨hu,hv,huv,hvu⟩ du dv L N
    have s := Data.st (d ⟨t,ht⟩)
    obtain ⟨cap,peak,a,b,fit⟩ := all ⟨t,ht⟩
    have pos := zero_lt_one.trans pk
    have travel := fixed_travel s cap c pos fit a b
    have valley := valley_fixed s.hp s.ho s.ha s.hb zero_lt_one s.hw
      s.hP s.hQ s.pq s.p s.q s.ab s.ba s.sub s.cap_pos cap fit
    simp only [one_mul] at valley huv
    have sol : EdgeExtraction.Sol n t.α t.a t.b areaN t.P t.Q u v :=
      ⟨build t.P_pos hu,build t.Q_pos hv,du,dv,huv,hvu⟩
    obtain ⟨r,hr⟩ := hit_lower s u v sol
    have V := valley u v sol.hu sol.hv (fun x => (s.maxima sol x).1) du dv huv hvu
    exact ⟨⟨r,peak.trans_le hr⟩,V.1,V.2,travel u v sol,
      fun _ _ _ hx hy ht => travel.floor s pD.le sol hx hy ht⟩
  · intro E x order valid l
    have ho' := (lt_min_iff.mp ho).1
    choose z ep pu origin hw using fun i => rows_cylinder ho' (E i) (order i) (x i) (valid i)
    have left : Tendsto (fun i => (E i).a) atTop (𝓝 0) :=
      l.congr fun i => by rw [(order i).2.1, sub_zero]
    have lp := exponent_at_edge (fun i => toBare (E i)) left
    have high : Tendsto (fun i => (z i).P) atTop atTop := by
      have v : Tendsto (fun i => (E i).p - 1) atTop (𝓝[>] 0) := by
        change Tendsto (fun i => (E i).p) atTop (𝓝 1) at lp
        exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using lp.sub_const 1,
          Eventually.of_forall fun i => sub_pos.mpr (E i).hp⟩
      simp_rw [ep,BareExponents.P,one_div]
      exact tendsto_inv_nhdsGT_zero.comp v
    let d := EdgeExtraction.Cylinder.shells z high
    obtain ⟨C,pc,δ,pδ,h⟩ := (EdgeExtraction.Cylinder.regular z high).cut.envelope
    have eq (i t) : d.w i t = w (E i) (x i) (z i).U t := hw i t
    have eqP (i) : d.P i = (E i).P := ep i
    refine ⟨fun i => (z i).U, fun i => ⟨pu i,origin i⟩, ⟨C,pc,δ,pδ,?_⟩, ?_⟩
    · filter_upwards [h] with i hi
      intro t r
      dsimp only [r]
      rw [← eq, ← eqP]
      exact ⟨d.pw i t,d.upper i t,hi t⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    let ψ := fun j => j + N
    have m : StrictMono ψ := fun _ _ a => Nat.add_lt_add_right a _
    have tail : (d.subseq ψ m).Tail C δ := fun j => hN (ψ j) (Nat.le_add_left _ _)
    obtain ⟨s⟩ := EdgeExtraction.Shells.select tail pc pδ
    obtain ⟨c,h0,p,a,i,massF,intX,localX,l1⟩ := selected_source s
    have logeq := selected_physical s
    let φ := ψ ∘ s.φ
    refine ⟨φ,m.comp s.strict,s.f,?_⟩
    intro X
    have rep : X = fun j => src (fun t => (d.subseq ψ m).w (s.φ j) t ^
        (d.subseq ψ m).P (s.φ j)) := by
      change X = fun j => src (fun t => d.w (φ j) t ^ d.P (φ j))
      simp_rw [eq,eqP]
      rfl
    rw [rep]
    refine ⟨c,h0,p,a,i,massF,intX,localX,l1,logeq,s.smooth,?_⟩
    let v := SecantSpectrum.standardPole n
    have hv : ‖v‖ = 1 := SecantSpectrum.standardPole_unit (E 0).hn
    have facts := (ConformalEndpoint.bare_endpoint_mass_identity ha ho (src s.f)
      h0 p a i logeq).2.2 v hv
    have line : (fun t : ℝ => src s.f (exp t • v)) = s.f := by
      funext t
      simp [src,norm_smul,hv,abs_of_pos (exp_pos t),(exp_pos t).ne']
    rw [line] at facts
    obtain ⟨_,_,rate,_,_,A,actsA,compact,uniq,gap,_⟩ := facts
    exact ⟨rate,A,actsA,compact,uniq,gap⟩
  · intro E F G opt order uw l
    let B := fun i => toBare (E i)
    obtain ⟨x,u,T,finite,cv,ident⟩ := (edges B F G opt order uw).1 l
    refine ⟨x,u,T,finite,cv,ident,?_⟩
    have left : Tendsto (fun i => (E i).a) atTop (𝓝 0) :=
      l.congr fun i => by rw [(uw i).1,sub_zero]
    obtain ⟨y,v,S,data,φ,sm,k,hk⟩ := SmallWeightAndStrip.left_edge_sources
      (E := B) (F := F) (G := G) (lt_min_iff.mp ho).1 opt order uw (exponent_at_edge B left)
    have same (i) : x i = y i ∧ u i = v i ∧ T i = S i := by
      obtain ⟨_,_,_,_,_,canonical⟩ := bound (B i) (order i) (uw i) (F i) (G i) (opt i)
      obtain ⟨hx,hu,ht⟩ := canonical (x i) (u i) (T i) ⟨(finite i).1.1,(finite i).2.1,
        (finite i).2.2.1,(finite i).2.2.2.1,(finite i).2.2.2.2.2⟩
      obtain ⟨hy,hv,hs⟩ := canonical (y i) (v i) (S i) ⟨(data i).1.1,(data i).2.1,
        (data i).2.2.1,(data i).2.2.2.1,(data i).2.2.2.2.2⟩
      exact ⟨hx.symm.trans hy,hu.symm.trans hv,ht.symm.trans hs⟩
    rw [← funext (fun i => (same i).1),← funext (fun i => (same i).2.1),
      ← funext (fun i => (same i).2.2)] at hk
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,loc,_,N,A,hN,_,_,spec,cA,_⟩ := hk
    have eq : k = f := by
      apply source_inj (E 0).hn
      funext y
      have lhs := (tendstoLocallyUniformlyOn_univ.mpr loc).tendsto_at (mem_univ y)
      have rhs := (tendstoLocallyUniformlyOn_univ.mpr cv.1).tendsto_at (mem_univ y)
      exact tendsto_nhds_unique lhs (rhs.comp sm.tendsto_atTop)
    subst k
    exact ⟨φ,A,sm,spec,(unique N hN) ▸ cA⟩

set_option maxHeartbeats 2400000 in
/-- Proposition 10. A single width on a compact interval of orders, including
the boundary min(P,Q) = 1. The second and third radial variational values
are attained for each solution, and the former is the Morse threshold. -/
theorem pure_prop_10_sublinear_strip (hn : 1 ≤ n)
    {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : α₂ < min 2 ((n:ℝ)/2)) :
    ∃ ε > 0, ∀ e : BareExponents n, IsUnweightedSymmetric e → e.α ∈ Icc α₁ α₂ →
      1 - ε < min e.P e.Q →
      ∃ U₀ V₀ F₀ G₀ : RF n,
        IsBarePotentialSystem e U₀ V₀ ∧ IsBareExtremal e F₀ G₀ ∧
        IsCenteredNormalization e U₀ V₀ F₀ G₀ ∧
        ∀ U V, IsBarePotentialSystem e U V →
          SamePotentialOrbit e U V U₀ V₀ ∧ SamePotentialOrbit e U₀ V₀ U V ∧
          (let m := mass e.P U
           let F := fun x => m ^ (-(1 / e.p)) * U x ^ e.P
           let G := fun x => m ^ (-(1 / e.q)) * V x ^ e.Q
           IsBareExtremal e F G ∧ SameNormalizedOrbit e F₀ G₀ F G) ∧
          ∃ (c : X n) (C : Forward e U V) (one f : LU e U) (s t : ℝ),
            RadAt c U ∧ RadAt c V ∧ IsCompactOperator C ∧
            (∀ k : LV e V, ∀ᵐ x, Integrable (rowL e V k x) volume ∧
              C k x = (∫ y, rowL e V k x y) / U x) ∧
            (∀ᵐ x, one x = 1) ∧ ‖one‖ = 1 ∧ RadAt c f ∧ ‖f‖ = 1 ∧ ⟪f, one⟫_ℝ = 0 ∧
            ‖(C†) f‖ ^ 2 = s ∧ e.P * e.Q * s = 1 ∧ e.P * e.Q * t < 1 ∧
            (∀ h : LU e U, RadAt c h → ‖h‖ = 1 → ⟪h, one⟫_ℝ = 0 →
              ‖(C†) h‖ ^ 2 ≤ s ∧ (⟪h, f⟫_ℝ = 0 → ‖(C†) h‖ ^ 2 ≤ t)) ∧
            ∃ h : LU e U, RadAt c h ∧ ‖h‖ = 1 ∧ ⟪h, one⟫_ℝ = 0 ∧
              ⟪h, f⟫_ℝ = 0 ∧ ‖(C†) h‖ ^ 2 = t := by
  obtain ⟨ε, hε, strip⟩ := Thm3iiStrip.bare_theorem_3ii_open_sublinear_strip hn h₁ h₂
  refine ⟨ε, hε, fun e uw order h => ?_⟩
  obtain ⟨U₀,V₀,F₀,G₀,s₀,o₀,n₀,orb⟩ := strip (toBare e) uw order h
  obtain ⟨u,v,_,_,hs,_,_,hm,_⟩ := bare_extremal_witness e
  have hm₀ := morse_of_orbit (toBare e) hs hm (orb u v hs).1
  refine ⟨U₀,V₀,F₀,G₀,s₀,o₀,n₀,fun U V hsol => ?_⟩
  obtain ⟨l,r,d⟩ := orb U V hsol
  have test := morse_of_orbit (toBare e) s₀ hm₀ r
  obtain ⟨c,C,u₁,f,s,t,⟨_,ru,rv,_,_,cmp,_,row,_⟩,_,hu,_,_,nu,_,rf,nf,hf,
    val,_,lt,_,ge,iff,bd,_,_,w,rad,nw,wo,wf,vw,_⟩ := Thm2Spec.bare_radial_spectrum (toBare e) U V hsol
  have eq : e.P * e.Q * s = 1 := le_antisymm (iff.mp test) ge
  exact ⟨l,r,d,c,C,u₁,f,s,t,ru,rv,cmp,row,hu,nu,rf,nf,hf,val,eq,
    (mul_lt_mul_of_pos_left lt (mul_pos e.P_pos e.Q_pos)).trans_eq eq,bd,w,rad,nw,wo,wf,vw⟩

set_option maxHeartbeats 2200000 in
/-- Proposition 11. Uniform two-sided index bounds and compactness modulo
a common translation and dilation, with norm convergence of the operators. -/
theorem pure_prop_11_bounded_idx (n : ℕ) :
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
    (∀ α ∈ StripOrder n, ∀ K : Set (ℝ × ℝ), IsCompact K →
      (∃ c > 0, ∃ C > 0, ∀ e : BareExponents n, OnArc α K e → min e.P e.Q ≤ 1 →
        ∀ U V, IsBarePotentialSystem e U V → (∃ x, centered e x U V) ∧
          ∀ x, centered e x U V → ∃ m, radialIndex (orient e) x m ∧ 1 ≤ m ∧
            c * (m : ℝ) ≤ energy e U ∧ energy e U ≤ C * (m : ℝ) ∧
            energy e U = mass e.Q V) ∧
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
          IsBarePotentialSystem e (radial e.a z.1) (radial e.b z.2) ∧
          indexAtMost e (radial e.a z.1) (radial e.b z.2) M ∧
          Tendsto (fun i => energy (E (φ i)) (U (φ i))) atTop (𝓝 (energy e (radial e.a z.1))) ∧
          Tendsto (fun i => ∫ w, V (φ i) w ^ ((E (φ i)).Q+1)) atTop
            (𝓝 (∫ w, radial e.b z.2 w ^ (e.Q+1))) ∧
          (∀ i, hasKernel (T i) (Function.swap (kernel (E (φ i)) (x i)))) ∧
          hasKernel A (Function.swap (kernel e z)) ∧ IsCompactOperator A ∧
          Tendsto T atTop (𝓝 A) ∧
          Tendsto (fun i => Real.sqrt ((E (φ i)).P * (E (φ i)).Q) • T i) atTop (𝓝 (Real.sqrt (e.P*e.Q) • A)))) := by
  intro lag G radial energy normalized kernel hasKernel threshold σ radialIndex orient
  -- Transport the orientation once, before forming the centered profiles.
  have orientation : orient = fun e =>
      ofBare (if e.Q ≤ 1 then toBare e else (toBare e).swap) := by
    funext e
    dsimp only [orient]
    split <;> rfl
  rw [orientation]
  intro centered indexAtMost α hα K hc
  constructor
  · obtain ⟨c, h, C, hC, bounds⟩ :=
      Thm3iiStrip.bare_theorem_3ii_energy_index (n := n) hα.1 hα.2 hc
    exact ⟨c, h, C, hC, fun e he => bounds (toBare e) he.1.1 he.1.2 he.2⟩
  · intro E U V M he hs sol idx
    obtain ⟨φ, e, data⟩ := Thm3iiStrip.bare_theorem_3ii_varying_compactness
      hα.1 hα.2 hc (fun i => toBare (E i)) U V M
      (fun i => (he i).1.1) (fun i => (he i).1.2) (fun i => (he i).2) hs sol idx
    exact ⟨φ, ofBare e, data⟩

set_option maxHeartbeats 2000000 in
private theorem stability_all (e : BareExponents n) :
    let stable (A : Type) (unit : A → A → Prop) (D d L : A → A → ℝ) :=
      ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ f g, unit f g →
        c * d f g ≤ D f g ∧ D f g ≤ 4 * d f g ∧ c' * L f g ≤ D f g
    stable (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
      (bareLpPowerDist e) ∧
    stable (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
      (bareLpPowerDistReal e) ∧
    stable (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
      (bareLpPowerDistComplex e) := by
  intro stable
  have transfer {c K L d D : ℝ} (hc : 0 < c) (hK : 0 < K) (lower : c * d ≤ D)
      (comp : L ≤ K * d) : c / K * L ≤ D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact (mul_le_mul_of_nonneg_left comp hc.le).trans
      (by rw [mul_left_comm, mul_comm D]; exact mul_le_mul_of_nonneg_left lower hK.le)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, k, hc, hk, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_nonneg (toBare e)
    refine ⟨c, k, hc, hk, ?_⟩
    rintro f g ⟨hf, hg, pf, pg, nf, ng⟩
    exact h f g hf hg nf ng pf pg
  · obtain ⟨c, _, hc, _, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_real (toBare e)
    obtain ⟨K, hk, comp⟩ := PowerUpperAll.bare_lp_le_mazur_real (toBare e)
    refine ⟨c, c / K, hc, div_pos hc hk, ?_⟩
    rintro f g ⟨hf, hg, nf, ng⟩
    obtain ⟨lo, hi, _⟩ := h f g hf.aemeasurable hg.aemeasurable nf ng
    rw [realMazur, show bareLpPowerDistReal e f g =
      barePowerDistAtReal e (max 2 e.p) (max 2 e.q) f g from rfl, realPower]
    refine ⟨lo, hi, transfer hc hk lo ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    exact comp f g hf.aemeasurable hg.aemeasurable nf ng
  · obtain ⟨c, _, hc, _, h⟩ :=
      HighOrderTwoSlot.bare_all_orders_two_slot_global_stability_complex (toBare e)
    obtain ⟨K, hk, comp⟩ := PowerUpperAll.bare_lp_le_mazur_complex (toBare e)
    refine ⟨c, c / K, hc, div_pos hc hk, ?_⟩
    rintro f g ⟨hf, hg, nf, ng⟩
    obtain ⟨lo, hi, _⟩ := h f g hf.aemeasurable hg.aemeasurable nf ng
    rw [complexMazur, show bareLpPowerDistComplex e f g =
      barePowerDistAtComplex e (max 2 e.p) (max 2 e.q) f g from rfl, complexPower]
    exact ⟨lo, hi, transfer hc hk lo (comp f g hf.aemeasurable hg.aemeasurable nf ng)⟩

open private physical_model SlotData SlotData.mk coord_cross all_identified cn cr cc
    realSphere complexSphere from HlsLean.Foundations.LocalBianchiEgnell

set_option maxHeartbeats 3500000 in
/-- Lemma 7 and Proposition 12. The four real coordinate limits encode
the complex bilinear cross term. The multiplier of a real coordinate is
2/p or 2/q, and that of an imaginary coordinate is one. The three sharp
coefficients use the same normal singular value. -/
theorem pure_lem_7_and_prop_12_local_const (e : BareExponents n) :
    let coord (i : Bool) (z : ℂ) := if i then z.im else z.re
    let slope (i : Bool) (p : ℝ) := if i then 1 else 2/p
    let disp (p : ℝ) (z : ℂ) := bareMazurMapComplex p z - 1
    let slot (μ : Measure (X n)) (F : RF n) (p : ℝ) (ε : ℕ → ℝ) (z : ℕ → CF n)
        (a : Bool → ℕ → Lp ℝ 2 μ) :=
      (∀ j, Measurable (z j)) ∧
      (∀ j, MemLp (fun x => (F x:ℂ) * (z j x - 1)) (ENNReal.ofReal p) volume) ∧
      (∀ j, MemLp (fun x => disp p (z j x)) 2 μ) ∧
      (∀ i j, ∀ᵐ x ∂μ, a i j x = coord i (disp p (z j x))) ∧
      (∀ j, (∫ x, ‖disp p (z j x)‖^2 ∂μ) ≤ ε j^2) ∧ (∀ j, (∫ x, ‖z j x‖ ^ p ∂μ) = 1)
    let weak (μ : Measure (X n)) (ε : ℕ → ℝ) (u : ℕ → Lp ℝ 2 μ) (w : Lp ℝ 2 μ) :=
      ∀ x : Lp ℝ 2 μ, Tendsto (fun j => ⟪(ε j)⁻¹ • u j,x⟫_ℝ) atTop (𝓝 ⟪w,x⟫_ℝ)
    let J := swFunctional n e.α e.β e.γ
    let S := (sharpSWConstant e).toReal
    let proj (F : RF n) (z : CF n) (i : Bool) := fun x => F x * coord i (z x - 1)
    (∃ (F G : RF n) (μ ν : Measure (X n)) (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ),
      IsBareExtremal e F G ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ h : RF n, Measurable h → (∫ x, h x * F x ^ e.p) = ∫ x, h x ∂μ) ∧
      (∀ h : RF n, Measurable h → (∫ x, h x * G x ^ e.q) = ∫ x, h x ∂ν) ∧
      IsCompactOperator C ∧
      (∀ (h k : RF n) (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν), Measurable h → Measurable k →
        ⇑u =ᵐ[μ] h → ⇑v =ᵐ[ν] k → MemLp (F*h) (ENNReal.ofReal e.p) volume →
        MemLp (G*k) (ENNReal.ofReal e.q) volume → J (F*h) (G*k) = S * ⟪u,C v⟫_ℝ) ∧
      ∀ (ε : ℕ → ℝ) (z w : ℕ → CF n) (a : Bool → ℕ → Lp ℝ 2 μ)
        (b : Bool → ℕ → Lp ℝ 2 ν), (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
        slot μ F e.p ε z a → slot ν G e.q ε w b →
        ∀ (i k : Bool) (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν), weak μ ε (a i) W → weak ν ε (b k) Z →
          Tendsto (fun j => S⁻¹ * J (proj F (z j) i) (proj G (w j) k) / ε j^2) atTop
            (𝓝 (slope i e.p * slope k e.q * ⟪W,C Z⟫_ℝ))) ∧
    (∀ f g, UnitNonneg e f g → bianchiEgnellDeficit e f g ≤ 4 * bareMazurDistSq e f g) ∧
    (∀ f g, UnitR e f g → bianchiEgnellDeficitReal e f g ≤ 4 * bareMazurDistSqReal e f g) ∧
    (∀ f g, UnitC e f g → bianchiEgnellDeficitComplex e f g ≤ 4 * bareMazurDistSqComplex e f g) ∧
    let sharp (A : Type) (unit : A → A → Prop) (D d : A → A → ℝ) (L : EReal) (c : ℝ) :=
      0 < c ∧ L = (c : EReal) ∧
        (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f g, unit f g → 0 < d f g → d f g < δ →
          (c - ε) * d f g ≤ D f g) ∧
        (∃ z : ℕ → A × A,
          (∀ j, unit (z j).1 (z j).2 ∧ 0 < d (z j).1 (z j).2) ∧
          Tendsto (fun j => d (z j).1 (z j).2) atTop (𝓝 0) ∧
          Tendsto (fun j => D (z j).1 (z j).2 / d (z j).1 (z j).2) atTop (𝓝 c)) ∧
        Tendsto (fun τ => sInf (stabilityRatios unit D d (Iic τ))) (𝓝[>] 0) (𝓝 (c : EReal))
    let κ := fun p : ℝ => min 1 (p - 1) / p
    let κs := fun p : ℝ =>
      sInf ((fun s : ℝ => (s^2 / p + (1 - 1/p) - (-1) * s^(2/p)) / (1 + s)^2) '' Ici 0)
    ∃ U V F G : RF n,
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧ IsCenteredNormalization e U V F G ∧
      ∃ μ ν : Measure (X n),
        μ = law e.P U ∧
        ν = volume.withDensity (fun y => (ENNReal.ofReal (mass e.P U))⁻¹ * ‖V y‖ₑ ^ (e.Q + 1)) ∧
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        ∃ (C : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (b : Lp ℝ 2 ν)
          (K : Submodule ℝ (Lp ℝ 2 μ)),
          (∀ k : Lp ℝ 2 ν, ∀ᵐ x, C k x = (∫ y, rowL e V k x y) / U x) ∧
          IsCompactOperator C ∧ (∀ᵐ x ∂μ, a x = 1) ∧ (∀ᵐ y ∂ν, b y = 1) ∧
          C b = a ∧ (C†) a = b ∧
          (∀ h : Lp ℝ 2 μ, (∫ x, h x ∂μ) = 0 → e.P * e.Q * ‖(C†) h‖ ^ 2 ≤ ‖h‖ ^ 2) ∧
          (∀ h, h ∈ K ↔ h = (e.P * e.Q) • C ((C†) h)) ∧
          Module.finrank ℝ K = (if 0 < e.β + e.γ then 1 else n + 1) ∧
          let N := ((ℝ ∙ a) ⊔ K)ᗮ
          let σ : ℝ := ‖(C†).comp N.subtypeL‖
          let c₀ := Real.sqrt ((e.p - 1) * (e.q - 1))
          0 < σ ∧ σ < c₀ ∧ c₀ < 1 ∧
          (∃ x ∈ N, ‖x‖ = 1 ∧ ‖(C†) x‖ = σ ∧ C ((C†) x) = σ ^ 2 • x) ∧
          let dp := 2 * (e.p - 1) / e.p^2
          let dq := 2 * (e.q - 1) / e.q^2
          let lamR := (dp + dq - Real.sqrt ((dp - dq)^2 + 16 * σ^2 / (e.p^2 * e.q^2))) / 2
          let lamI := (1 - c₀) / 2
          let cN := min (min (κ e.p) (κ e.q)) lamR
          let cR := min (min (κs e.p) (κs e.q)) lamR
          0 < lamR ∧
          sharp (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
            (c_loc e) cN ∧
          sharp (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
            (c_locReal e) cR ∧
          sharp (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
            (c_locComplex e) (min cR lamI) := by
  intro coord slope disp slot weak J S proj
  obtain ⟨⟨_,_,_,_,plus⟩, ⟨_,_,_,_,real⟩, ⟨_,_,_,_,cmplx⟩⟩ :=
    stability_all e
  refine ⟨?_, fun f g h => (plus f g h).2.1, fun f g h => (real f g h).2.1,
    fun f g h => (cmplx f g h).2.1, ?_⟩
  · obtain ⟨_,D,R,_,_,_⟩ := physical_model (toBare e)
    have s : S = LiebExistence.sharpConst (toBare e).toGlobal :=
      congrArg ENNReal.toReal (BareBridge.sharpSWConstant_eq_global_sharp (toBare e))
    have j (f g : RF n) : J f g = (toBare e).toGlobal.pairing (f,g) :=
      Bare.swFunctional_eq_global_pairing (toBare e) f g
    have l := D.left
    have r := D.right
    have joint := @D.joint
    rw [R.base] at l r joint
    refine ⟨D.F.1,D.F.2,D.μ,D.ν,D.C,
      (BareBridge.isBareExtremal_iff_global_extremal (toBare e) _ _).mpr D.ext,
      D.probμ,D.probν,l,r,D.compactC,?_,?_⟩
    · intro h k u v mh mk hu hv fh gk
      rw [j,s]
      exact joint mh mk u v hu hv fh gk
    · rintro ε z w a b he hz ⟨m,i,d,r₁,c,u⟩ ⟨m',i',d',r₂,c',u'⟩ l k W Z hw hv
      let A : SlotData D.μ e.p D.F.1 ε := SlotData.mk z a m i d r₁ c u
      let B : SlotData D.ν e.q D.F.2 ε := SlotData.mk w b m' i' d' r₂ c' u'
      simp only [s, j]
      exact coord_cross R he hz A B l k hw hv
  · intro sharp κ κs
    obtain ⟨U, V, F, G, hs, he, hnorm, μ, ν, hm, hμ, hν, C, a, b, K, hC, cmp,
        ha, hb, row, col, bound, ker, dim, hσ, hσc, hc, att, pos, _, eqn, eqr, eqc⟩ :=
      all_identified (toBare e)
    refine ⟨U, V, F, G, hs, he, hnorm, μ, ν, hm.1, hm.2, hμ, hν, C, a, b, K, hC, cmp,
      ha, hb, row, col, bound, ker, dim, ?_⟩
    intro N σ c₀
    refine ⟨hσ, hσc, hc, att, ?_⟩
    intro dp dq lamR lamI cN cR
    have hn : cn (toBare e) = cN := eqn
    have hr : cr (toBare e) = cR := eqr
    have hx : cc (toBare e) = min cR lamI := eqc
    refine ⟨pos, ?_, ?_, ?_⟩
    · rw [← hn]
      obtain ⟨_, p, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_nonneg (toBare e)
      refine localLimit (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e)
        (cn (toBare e)) (fun z => realSphere (toBare e) z ∧ (∀ᵐ x, 0 ≤ z.1 x) ∧ ∀ᵐ y, 0 ≤ z.2 y)
        (fun z => bareMazurDistSq e z.1 z.2) ?_ (fun _ => rfl) p lower seq
      intro z
      constructor
      · rintro ⟨a, b, c, d, f, g⟩
        exact ⟨⟨a, b, f, g⟩, c, d⟩
      · rintro ⟨⟨a, b, f, g⟩, c, d⟩
        exact ⟨a, b, c, d, f, g⟩
    · rw [← hr]
      obtain ⟨_, p, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_real (toBare e)
      refine localLimit (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e)
        (cr (toBare e)) (realSphere (toBare e)) (fun z =>
          ComplexExt.signedRealMazurDistSq (toBare e) z.1 z.2) ?_
        (fun z => realMazur e z.1 z.2) p lower seq
      intro z
      constructor
      · rintro ⟨f, g, a, b⟩
        exact ⟨f.aemeasurable, g.aemeasurable, a, b⟩
      · rintro ⟨f, g, a, b⟩
        exact ⟨⟨f.aestronglyMeasurable, a.trans_lt ENNReal.one_lt_top⟩,
          ⟨g.aestronglyMeasurable, b.trans_lt ENNReal.one_lt_top⟩, a, b⟩
    · rw [← hx]
      obtain ⟨_, p, _, _, lower, seq, _⟩ := LocalBE.bare_local_bianchi_egnell_exact_complex (toBare e)
      refine localLimit (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e)
        (cc (toBare e)) (complexSphere (toBare e)) (fun z =>
          ComplexExt.complexMazurDistSq (toBare e) z.1 z.2) ?_
        (fun z => complexMazur e z.1 z.2) p lower seq
      intro z
      constructor
      · rintro ⟨f, g, a, b⟩
        exact ⟨f.aemeasurable, g.aemeasurable, a, b⟩
      · rintro ⟨f, g, a, b⟩
        exact ⟨⟨f.aestronglyMeasurable, a.trans_lt ENNReal.one_lt_top⟩,
          ⟨g.aestronglyMeasurable, b.trans_lt ENNReal.one_lt_top⟩, a, b⟩

open private orbit_data from HlsLean.Foundations.HighOrderTwoSlotStability
open private lp_slot from HlsLean.Foundations.PowerSharpnessAllOrders
open private deficit_limit from HlsLean.Foundations.TwoSlotStability

private theorem distance_limit {A : Type} (unit : A → A → Prop) (D d L : A → A → ℝ)
    (stab : ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ f g, unit f g →
      c * d f g ≤ D f g ∧ D f g ≤ 4 * d f g ∧ k * L f g ≤ D f g)
    (pos : ∀ f g, 0 ≤ d f g) (f g : ℕ → A) (u : ∀ i, unit (f i) (g i))
    (h : Tendsto (fun i => D (f i) (g i)) atTop (𝓝 0)) :
    Tendsto (fun i => d (f i) (g i)) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,bound⟩ := stab
  have t := h.div_const c
  rw [zero_div] at t
  refine squeeze_zero (fun i => pos _ _) (fun i => (le_div_iff₀ hc).mpr ?_) t
  rw [mul_comm]
  exact (bound _ _ (u i)).1

open Global SmoothDependence Stability LiebExistence TwoSlot.Physical in
private theorem slot_limit {p : ℝ} (hp : 1 < p) (f : ℕ → RF n) (F : RF n)
    (hf : ∀ i, UnitLp volume p (f i)) (hF : UnitLp volume p F)
    (l : Tendsto (fun i => mazurDistSq volume p (f i) F) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - F) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let a := max 2 p
  have ha : 0 < a := lt_of_lt_of_le two_pos (le_max_left _ _)
  have k := l.const_mul (comparison 2 p)
  rw [mul_zero] at k
  have bound : Tendsto (fun i => (eLpNorm (f i - F) (ENNReal.ofReal p) volume).toReal ^ a)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => rpow_nonneg ENNReal.toReal_nonneg _)
      (fun i => lp_slot hp (hf i) hF le_rfl) k
  apply (ENNReal.tendsto_toReal_zero_iff (fun i => ((hf i).1.sub hF.1).2.ne)).mp
  have b := bound.rpow_const (p := a⁻¹) (Or.inr (inv_nonneg.mpr ha.le))
  simpa only [Real.zero_rpow (inv_ne_zero ha.ne'), rpow_rpow_inv ENNReal.toReal_nonneg ha.ne'] using b

open Global SmoothDependence Stability LiebExistence TwoSlot.Physical in
private theorem align_pair (e : BareExponents n) {F z : Pair n}
    (hF : (toBare e).toGlobal.extremal F) (hz : PositiveUnit (toBare e).toGlobal z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ) (b : X n), 0 < ρ ∧ (IsWeighted e → b = 0) ∧
      let E := (toBare e).toGlobal
      let w := shift b (dilatePair E ρ z)
      PositiveUnit E w ∧ cost E w F ≤ distanceSq E z + ε := by
  let E := (toBare e).toGlobal
  have lt : distanceSq E z < distanceSq E z + ε := lt_add_of_pos_right _ hε
  obtain ⟨_, ⟨G,hG,rfl⟩, near⟩ := exists_lt_of_csInf_lt ((optimizers_ne E).image _) lt
  obtain ⟨ρ,b,hρ,hb,l,r⟩ := (orbit_data (toBare e)).2 G.1 G.2 F.1 F.2
    ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr hG)
    ((BareBridge.isBareExtremal_iff_global_extremal _ _ _).mpr hF)
  let w := shift b (dilatePair E ρ z)
  let H := shift b (dilatePair E ρ G)
  refine ⟨ρ,b,hρ,hb,positive_shift b (positive_dilate hρ hz),?_⟩
  have eq : cost E w F = cost E w H := by
    change F.1 =ᵐ[volume] H.1 at l
    change F.2 =ᵐ[volume] H.2 at r
    apply congrArg₂ (· + ·)
    · exact integral_congr_ae (l.mono fun x hx => by dsimp only; rw [hx])
    · exact integral_congr_ae (r.mono fun x hx => by dsimp only; rw [hx])
  change cost E w F ≤ _
  rw [eq,cost_shift,cost_dilate E hρ]
  exact near.le

private theorem positive_unit {e : BareExponents n} {f g : RF n} (h : UnitNonneg e f g) :
    SmoothDependence.PositiveUnit (toBare e).toGlobal (f,g) :=
  ⟨(Bare.unitPair_iff_eLpNorm_eq_one (toBare e) f g).mpr
    ⟨h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩, h.2.2.1.and h.2.2.2.1⟩

open Global SmoothDependence Stability LiebExistence TwoSlot.Physical in
set_option maxHeartbeats 2500000 in
/-- Proposition 13. One common similarity per pair sends the whole sequence
to any chosen positive optimizer. Every unit limit of a maximizing sequence
lies on that orbit. The squared Mazur distance tends to zero in each class. -/
theorem pure_prop_13_nonradial_comp (e : BareExponents n) :
    let near (A : Type) (unit : A → A → Prop) (D d : A → A → ℝ) :=
      ∀ f g : ℕ → A, (∀ i, unit (f i) (g i)) →
        Tendsto (fun i => D (f i) (g i)) atTop (𝓝 0) →
        Tendsto (fun i => d (f i) (g i)) atTop (𝓝 0)
    near (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) ∧
    near (RF n) (UnitR e) (bianchiEgnellDeficitReal e) (bareMazurDistSqReal e) ∧
    near (CF n) (UnitC e) (bianchiEgnellDeficitComplex e) (bareMazurDistSqComplex e) ∧
    (∃ F G, IsBareExtremal e F G) ∧
    ∀ f g : ℕ → RF n, (∀ i, UnitNonneg e (f i) (g i)) →
      Tendsto (fun i => bianchiEgnellDeficit e (f i) (g i)) atTop (𝓝 0) →
      ∀ F G, IsBareExtremal e F G →
      (∃ (ρ : ℕ → ℝ) (b : ℕ → X n), (∀ i, 0 < ρ i ∧ (IsWeighted e → b i = 0)) ∧
        Tendsto (fun i => eLpNorm
          ((fun x => ρ i ^ ((n:ℝ)/e.p) * f i (ρ i • (x-b i))) - F)
          (ENNReal.ofReal e.p) volume) atTop (𝓝 0) ∧
        Tendsto (fun i => eLpNorm
          ((fun x => ρ i ^ ((n:ℝ)/e.q) * g i (ρ i • (x-b i))) - G)
          (ENNReal.ofReal e.q) volume) atTop (𝓝 0)) ∧
      ∀ u v, UnitNonneg e u v →
        Tendsto (fun i => ∫ x, |f i x - u x| ^ e.p) atTop (𝓝 0) →
        Tendsto (fun i => ∫ y, |g i y - v y| ^ e.q) atTop (𝓝 0) →
        IsBareExtremal e u v ∧ SameNormalizedOrbit e F G u v := by
  intro near
  obtain ⟨hp,hr,hc⟩ := stability_all e
  have plus : near (RF n) (UnitNonneg e) (bianchiEgnellDeficit e) (bareMazurDistSq e) := by
    refine distance_limit _ _ _ _ hp ?_
    intro f g
    apply Real.sInf_nonneg
    rintro _ ⟨_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨ex,orb⟩ := orbit_data (toBare e)
  refine ⟨plus, distance_limit _ _ _ _ hr ?_, distance_limit _ _ _ _ hc ?_, ex, ?_⟩
  · intro f g
    apply Real.sInf_nonneg
    rintro _ ⟨_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  · intro f g
    apply Real.sInf_nonneg
    rintro _ ⟨_,_,_,rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  intro f g hu hd F G opt
  let E := (toBare e).toGlobal
  let z : ℕ → Pair n := fun i => (f i,g i)
  have hz (i) : PositiveUnit E (z i) := positive_unit (hu i)
  have he := (BareBridge.isBareExtremal_iff_global_extremal (toBare e) F G).mp opt
  constructor
  · choose ρ b h using fun i => align_pair e he (hz i) (ε := 1/((i:ℝ)+1)) (by positivity)
    let w := fun i => shift (b i) (dilatePair E (ρ i) (z i))
    have l : Tendsto (fun i => distanceSq E (z i)) atTop (𝓝 0) :=
      (plus f g hu hd).congr fun i => BareBridge.bareMazurDistSq_eq_smooth (toBare e) _ _
    have t := l.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [zero_add] at t
    have left (i) : 0 ≤ mazurDistSq volume E.p (w i).1 F := integral_nonneg fun _ => sq_nonneg _
    have right (i) : 0 ≤ mazurDistSq volume E.r (w i).2 G := integral_nonneg fun _ => sq_nonneg _
    refine ⟨ρ,b,fun i => ⟨(h i).1,(h i).2.1⟩,?_,?_⟩
    · exact slot_limit e.hp (fun i => (w i).1) F
        (fun i => (unit_slots (h i).2.2.1.1).1) (unit_slots he.1).1
        (squeeze_zero left (fun i => (le_add_of_nonneg_right (right i)).trans (h i).2.2.2) t)
    · exact slot_limit e.hq (fun i => (w i).2) G
        (fun i => (unit_slots (h i).2.2.1.1).2) (unit_slots he.1).2
        (squeeze_zero right (fun i => (le_add_of_nonneg_left (left i)).trans (h i).2.2.2) t)
  · intro u v unit hf hg
    have h := positive_unit unit
    have l := deficit_limit h.1 (fun i => (hz i).1) hf hg
    have t : Tendsto (fun i => deficit E (z i)) atTop (𝓝 0) :=
      hd.congr fun i => BareBridge.bianchiEgnellDeficit_eq_smooth (toBare e) _ _
    have ext := (BareBridge.isBareExtremal_iff_global_extremal (toBare e) u v).mpr
      ((deficit_zero h).mp (tendsto_nhds_unique l t))
    exact ⟨ext,orb F G u v opt ext⟩

open private existsLaw model_apply fullKernelData mass_eq_integral
  from HlsLean.Foundations.LocalBianchiEgnell
open private rightTranslation from HlsLean.Foundations.Theorem2FullSpectrum

open TwoSlot.Physical in
set_option maxHeartbeats 4300000 in
/-- Small weights. Repowering preserves both Mazur vectors and transfers
the deficit uniformly on the positive unit sphere. In the final clause
the reference is the fixed unweighted optimizer. At squared displacement
much larger than the weight the unit displacements converge strongly
along a subsequence. Removing the dilation component identifies the
translation direction. The two L² spaces use the optimizer densities. -/
theorem pure_lem_8_vanishing_weights (e : BareExponents n) (o : IsUnweightedSymmetric e) :
    let based (d : BareExponents n) := d.α = e.α ∧ d.a = e.a + d.β ∧ d.b = e.b + d.γ
    let u (d : BareExponents n) (f : RF n) := fun x => f x ^ (d.p / e.p)
    let v (d : BareExponents n) (g : RF n) := fun y => g y ^ (d.q / e.q)
    (∃ C > 0, ∀ d, based d → d.β + d.γ ≤ e.α / 2 →
      ∀ f g, UnitNonneg d f g →
        UnitNonneg e (u d f) (v d g) ∧
        (∀ᵐ x, bareMazurMap e.p (u d f x) = bareMazurMap d.p (f x) ∧
          bareMazurMap e.q (v d g x) = bareMazurMap d.q (g x)) ∧
        bianchiEgnellDeficit e (u d f) (v d g) ≤ bianchiEgnellDeficit d f g + C * (d.β + d.γ)) ∧
    (∀ (E : ℕ → BareExponents n) (f g : ℕ → RF n), (∀ i, based (E i)) →
      Tendsto (fun i => (E i).β + (E i).γ) atTop (𝓝 0) →
      (∀ i, UnitNonneg (E i) (f i) (g i)) →
      Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i)) atTop (𝓝 0) →
      Tendsto (fun i => bianchiEgnellDeficit e (u (E i) (f i)) (v (E i) (g i))) atTop (𝓝 0) ∧
      Tendsto (fun i => bareMazurDistSq e (u (E i) (f i)) (v (E i) (g i))) atTop (𝓝 0)) ∧
    ∃ (U V F G : RF n) (μ ν : Measure (X n)) (pole : X n) (D : Lp ℝ 2 μ),
      IsBarePotentialSystem e U V ∧ IsBareExtremal e F G ∧ IsCenteredNormalization e U V F G ∧
      μ = law e.P U ∧
      ν = volume.withDensity (fun y => (ENNReal.ofReal (mass e.P U))⁻¹ * ‖V y‖ₑ ^ (e.Q + 1)) ∧
      ‖pole‖ = 1 ∧ D ≠ 0 ∧
      (let h := fun t : ℝ => exp (e.a*t) * U (exp t • pole)
       ∀ᵐ x, D x = deriv h (log ‖x‖) / h (log ‖x‖)) ∧
      ∀ (E : ℕ → BareExponents n) (f g : ℕ → RF n) (ε : ℕ → ℝ),
        (∀ i, based (E i)) → (∀ i, UnitNonneg (E i) (f i) (g i)) →
        (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
        Tendsto (fun i => (E i).β + (E i).γ) atTop (𝓝 0) →
        Tendsto (fun i => ((E i).β + (E i).γ) / ε i^2) atTop (𝓝 0) →
        Tendsto (fun i => bianchiEgnellDeficit (E i) (f i) (g i) / ε i^2) atTop (𝓝 0) →
        let l := fun i => u (E i) (f i)
        let r := fun i => v (E i) (g i)
        (∀ i, (∫ x, ‖bareMazurMap e.p (l i x) - bareMazurMap e.p (F x)‖^2) +
              (∫ x, ‖bareMazurMap e.q (r i x) - bareMazurMap e.q (G x)‖^2) = ε i^2) →
        ∃ (φ : ℕ → ℕ) (A : ℕ → Lp ℝ 2 μ) (B : ℕ → Lp ℝ 2 ν)
            (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν),
          StrictMono φ ∧
          (∀ j, (∀ᵐ x, A j x = (l (φ j) x / F x) ^ (e.p/2) - 1) ∧
                (∀ᵐ x, B j x = (r (φ j) x / G x) ^ (e.q/2) - 1)) ∧
          Tendsto (fun j => (ε (φ j))⁻¹ • A j) atTop (𝓝 W) ∧
          Tendsto (fun j => (ε (φ j))⁻¹ • B j) atTop (𝓝 Z) ∧
          ‖W‖^2 + ‖Z‖^2 = 1 ∧
          (Tendsto (fun j => ⟪(ε (φ j))⁻¹ • A j, D⟫_ℝ) atTop (𝓝 0) →
            ∃ d : X n, d ≠ 0 ∧
              (∀ᵐ x, W x = -deriv (fun t : ℝ => U (x + t • d)) 0 / U x) ∧
              (∀ᵐ y, e.P * Z y =
                (e.q * e.Q / e.p) * (-deriv (fun t : ℝ => V (y + t • d)) 0 / V y))) := by
  intro based u v
  obtain ⟨C,hC,transfer⟩ := SmallWeightAndStrip.deficit_transfer (e := toBare e) o
  refine ⟨⟨C,hC,fun d hd ht f g hu => ?_⟩,?_,?_⟩
  · have l := SmallWeightAndStrip.repower_unit (d := toBare d) (f := f) (g := g) hu (toBare e)
    exact ⟨l.1,l.2,transfer (toBare d) hd ht f g hu⟩
  · intro E f g h t m l
    have base := SmallWeightAndStrip.base_maximizing (e := toBare e)
      (E := fun i => toBare (E i)) (f := f) (g := g) o h t m l
    exact ⟨base, (pure_prop_13_nonradial_comp e).1 (fun i => u (E i) (f i))
      (fun i => v (E i) (g i)) (fun i => (SmallWeightAndStrip.repower_unit
        (d := toBare (E i)) (f := f i) (g := g i) (m i) (toBare e)).1) base⟩
  obtain ⟨S,F₀,G₀,hs,hf,hn,hv,hL⟩ := existsLaw (toBare e)
  let T := profile S
  have ext : IsBareExtremal e T.1 T.2 := by
    refine model_apply hf hn hv hL (fun _ _ _ => IsBareExtremal e T.1 T.2) ?_
    intro D _ _ _ h _
    have hd := D.ext
    rw [h] at hd
    exact (BareBridge.isBareExtremal_iff_global_extremal (toBare e) _ _).mpr hd
  have center : IsCenteredNormalization e S.U S.V T.1 T.2 := by
    refine ⟨hn.1,?_⟩
    have := S.neZero
    filter_upwards [volume.ae_ne (0 : X n)] with x hx
    simp only [T,profile,abs_of_pos (S.regU.pos _ hx),abs_of_pos (S.regV.pos _ hx),
      mass_eq_integral S]
    exact ⟨rfl,rfl⟩
  refine ⟨S.U,S.V,T.1,T.2,S.probU,S.probV,S.pole,S.dilationMode,hs,ext,center,
    ?_,?_,S.pole_norm,S.dilationMode_ne_zero,dilation_ae S,?_⟩
  · have eq := S.probU_eq_withDensity
    rw [mass_eq_integral S] at eq
    exact eq
  · have eq := S.probV_eq_withDensity
    rw [mass_eq_integral S] at eq
    exact eq
  intro E f g ε h unit p l t small low L R norm
  let z := fun i => (L i,R i)
  let b := (toBare e).toGlobal
  have m (i) : UnitNonneg e (L i) (R i) :=
    (SmallWeightAndStrip.repower_unit (d := toBare (E i))
      (f := f i) (g := g i) (unit i) (toBare e)).1
  have hcost (i) : cost b (z i) T = ε i^2 := norm i
  have hd : Tendsto (fun i => SmoothDependence.deficit b (z i) / ε i^2) atTop (𝓝 0) := by
    have lim := low.add (small.const_mul C)
    rw [mul_zero,zero_add] at lim
    have eq (i) : SmoothDependence.deficit b (z i) = bianchiEgnellDeficit e (L i) (R i) :=
      (BareBridge.bianchiEgnellDeficit_eq_smooth (toBare e) _ _).symm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · exact Eventually.of_forall fun i => by
        rw [eq]
        exact div_nonneg (SmallWeightAndStrip.deficit_nonneg
          (e := toBare e) (f := L i) (g := R i) (m i)) (sq_nonneg _)
    · filter_upwards [t.eventually (gt_mem_nhds (half_pos e.hα_pos))] with i ti
      rw [eq,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right
        (transfer (toBare (E i)) (h i) ti.le (f i) (g i) (unit i)) (sq_nonneg _)
  let Q := fun (μ ν : Measure (X n)) (M : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ) =>
    ∃ (φ : ℕ → ℕ) (W : Lp ℝ 2 μ) (Z : Lp ℝ 2 ν)
        (A : ℕ → Lp ℝ 2 μ) (B : ℕ → Lp ℝ 2 ν),
      StrictMono φ ∧
      (∀ j, (∀ᵐ x, A j x = (L (φ j) x / T.1 x) ^ (e.p/2) - 1) ∧
            (∀ᵐ x, B j x = (R (φ j) x / T.2 x) ^ (e.q/2) - 1)) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • A j) atTop (𝓝 W) ∧
      Tendsto (fun j => (ε (φ j))⁻¹ • B j) atTop (𝓝 Z) ∧ ‖W‖^2 + ‖Z‖^2 = 1 ∧
      W = (e.P * e.Q) • M (M.adjoint W) ∧ Z = (e.q * e.Q / e.p) • M.adjoint W
  have flatLimit : Q S.probU S.probV S.fullOp := by
    refine model_apply hf hn hv hL Q ?_
    intro D reg _ _ hF _
    have dist (i) : cost b (z i) D.F = ε i^2 := by rw [hF]; exact hcost i
    have ratio : Tendsto (fun i => cost b (z i) D.F / ε i^2) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun i => by rw [dist,div_self (sq_pos_of_pos (p i)).ne']
    have data := flat reg (z := z) (fun i => positive_unit (e := e) (m i)) p l
      (fun i => (dist i).le) ratio hd
    simp only [Represents,hF] at data
    exact data
  obtain ⟨φ,W,Z,A,B,sm,rep,la,lb,one,w,z'⟩ := flatLimit
  refine ⟨φ,A,B,W,Z,sm,rep,la,lb,one,?_⟩
  intro ortho
  have orth : ⟪W,S.dilationMode⟫_ℝ = 0 :=
    tendsto_nhds_unique (la.inner tendsto_const_nhds) ortho
  have ker := S.mem_linKer_iff.mpr w
  rw [(fullKernelData S hv).2.2 o.1 o.2] at ker
  obtain ⟨⟨d,a⟩,eq⟩ := ker
  change S.transLinear o.1 o.2 d + a • S.dilationMode = W at eq
  have odd : ⟪S.transLinear o.1 o.2 d,S.dilationMode⟫_ℝ = 0 := by
    by_cases dd : d = 0
    · simp [dd]
    have k := (S.reflectIso d).inner_map_map (S.transLinear o.1 o.2 d) S.dilationMode
    erw [S.transLinear_odd o.1 o.2 d, S.dilationMode_radial d dd, inner_neg_left] at k
    linarith
  rw [← eq,inner_add_left,odd,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq] at orth
  have a0 := (mul_eq_zero.mp orth).resolve_right (sq_pos_of_pos
    (norm_pos_iff.mpr S.dilationMode_ne_zero)).ne'
  rw [a0,zero_smul,add_zero] at eq
  have nd : d ≠ 0 := by
    intro d0
    have zero : W = 0 := by rw [← eq,d0,map_zero]
    rw [zero,map_zero,smul_zero] at z'
    simp [zero,z'] at one
  refine ⟨d,nd,?_,?_⟩
  · rw [← eq]
    exact S.volume_ac_probU.ae_eq (S.transMode_ae o.1 o.2 d)
  · have j := S.volume_ac_probV.ae_le (rightTranslation S o.1 o.2 d nd)
    rw [← eq] at z'
    rw [z']
    filter_upwards [j,S.volume_ac_probV.ae_eq (Lp.coeFn_smul (e.q * e.Q / e.p)
      (S.fullOp.adjoint (S.transLinear o.1 o.2 d))),
      S.volume_ac_probV.ae_eq (Lp.coeFn_smul e.P (S.fullOp.adjoint (S.transLinear o.1 o.2 d)))]
      with y hy l₁ l₂
    change (e.P • (S.fullOp.adjoint (S.transLinear o.1 o.2 d))) y = _ at hy
    rw [l₁,Pi.smul_apply,smul_eq_mul,mul_left_comm]
    exact congrArg (fun r : ℝ => (e.q * e.Q / e.p) * r) (l₂.symm.trans hy)

private theorem pairInf {A : Type} (opt : A → A → Prop) (cost : A × A → ℝ) :
    sInf {r : ℝ | ∃ z ∈ {z : A × A | opt z.1 z.2}, r = cost z} =
    sInf {r : ℝ | ∃ f g, opt f g ∧ r = cost (f, g)} := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨⟨f, g⟩, h, h'⟩
    exact ⟨f, g, h, h'⟩
  · rintro ⟨f, g, h, h'⟩
    exact ⟨(f, g), h, h'⟩

set_option maxHeartbeats 3200000 in
/-- Remark 2. Duality preserves the Mazur image. Mixed distances have a
quadratic bound in each class. For pure dual distances the single-slot
threshold is sharp, and a common pair defeats all three global bounds. -/
theorem pure_rem_2_dual_dist (e : BareExponents n) :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
        [BorelSpace E] [SecondCountableTopology E] (q : ℝ), 1 < q → ∀ f : X n → E,
        AEMeasurable f volume → eLpNorm f (ENNReal.ofReal q) volume = 1 →
        let q' := q / (q - 1)
        let J := fun x => ‖f x‖ ^ (q - 2) • f x
        eLpNorm J (ENNReal.ofReal q') volume = 1 ∧
          ∀ x, ‖J x‖ ^ (q'/2 - 1) • J x = ‖f x‖ ^ (q/2 - 1) • f x) ∧
    let mixed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (unit opt : (X n → E) → (X n → E) → Prop) (D : (X n → E) → (X n → E) → ℝ) :=
      let N (p : ℝ) (f : X n → E) := if p ≤ 2 then f else fun x => ‖f x‖ ^ (p - 2) • f x
      let t (p : ℝ) := if p ≤ 2 then p else p / (p - 1)
      let cost (p : ℝ) (f F : X n → E) :=
        (eLpNorm (N p f - N p F) (ENNReal.ofReal (t p)) volume).toReal ^ 2
      ∃ k > (0 : ℝ), ∀ f g, unit f g →
        k * sInf {r : ℝ | ∃ F G, opt F G ∧ r = cost e.p f F + cost e.q g G} ≤ D f g
    (mixed ℝ (UnitNonneg e) (IsBareExtremal e) (bianchiEgnellDeficit e) ∧
    mixed ℝ (UnitR e) (IsBareExtremalReal e) (bianchiEgnellDeficitReal e) ∧
    mixed ℂ (UnitC e) (IsBareExtremalComplex e) (bianchiEgnellDeficitComplex e)) ∧
    let dual (p : ℝ) (f : RF n) := fun x => ‖f x‖ ^ (p - 2) • f x
    let dualC (p : ℝ) (f : CF n) := fun x => ‖f x‖ ^ (p - 2) • f x
    let cost (p : ℝ) (f F : RF n) :=
      (eLpNorm (dual p f - dual p F) (ENNReal.ofReal (p / (p - 1))) volume).toReal ^ 2
    let costC (p : ℝ) (f F : CF n) :=
      (eLpNorm (dualC p f - dualC p F) (ENNReal.ofReal (p / (p - 1))) volume).toReal ^ 2
    let J (f g : RF n) := sInf {d | ∃ F G, IsBareExtremal e F G ∧
      d = cost e.p f F + cost e.q g G}
    let JR (f g : RF n) := sInf {d | ∃ F G, IsBareExtremalReal e F G ∧
      d = cost e.p f F + cost e.q g G}
    let JC (f g : CF n) := sInf {d | ∃ F G, IsBareExtremalComplex e F G ∧
      d = costC e.p f F + costC e.q g G}
    (min e.p e.q < 2 ∧ ¬ (2 ≤ e.p ∧ 2 ≤ e.q)) ∧
    ((∃ k > (0 : ℝ), ∀ f g, UnitNonneg e f g → (∃ F, IsBareExtremal e F g) →
      k * J f g ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.p) ∧
    ((∃ k > (0 : ℝ), ∀ f g, UnitNonneg e f g → (∃ G, IsBareExtremal e f G) →
      k * J f g ≤ bianchiEgnellDeficit e f g) ↔ 2 ≤ e.q) ∧
    ∀ c > (0 : ℝ), ∃ f g : RF n, UnitNonneg e f g ∧
      bianchiEgnellDeficit e f g < c * J f g ∧
      bianchiEgnellDeficitReal e f g < c * JR f g ∧
      let u := fun x => (f x : ℂ)
      let v := fun y => (g y : ℂ)
      bianchiEgnellDeficitComplex e u v < c * JC u v := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ _ _ q hq f hm hu
    exact PowerUpperAll.bare_dual_map_unit_mazur hq f hm hu
  intro mixed
  refine ⟨?_, ?_⟩
  swap
  · intro dual dualC cost costC J JR JC
    obtain ⟨hp, hq⟩ := PowerUpperAll.bare_dual_map_slot_criterion (toBare e)
    refine ⟨PowerUpperAll.bare_critical_dual_range (toBare e), hp, hq, ?_⟩
    intro c hc
    obtain ⟨f, g, h, a, b, d⟩ := PowerUpperAll.bare_pure_dual_failure (toBare e) c hc
    refine ⟨f, g, h, a, ?_, ?_⟩
    · have eq := realCosts e (fun F G => cost e.p f F + cost e.q g G) (by
        intro F G H K h k
        have h₁ : dual e.p F =ᵐ[volume] dual e.p H := h.mono fun _ w => by simp only [dual, w]
        have h₂ : dual e.q G =ᵐ[volume] dual e.q K := k.mono fun _ w => by simp only [dual, w]
        unfold cost
        rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₁),
            eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₂)])
      unfold JR
      rw [eq]
      exact b
    · intro u v
      have eq := complexCosts e (fun F G => costC e.p u F + costC e.q v G) (by
        intro F G H K h k
        have h₁ : dualC e.p F =ᵐ[volume] dualC e.p H := h.mono fun _ w => by simp only [dualC, w]
        have h₂ : dualC e.q G =ᵐ[volume] dualC e.q K := k.mono fun _ w => by simp only [dualC, w]
        unfold costC
        rw [eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₁),
            eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub h₂)])
      unfold JC
      rw [eq]
      exact d
  have transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (unit opt : (X n → E) → (X n → E) → Prop) (D : (X n → E) → (X n → E) → ℝ)
      (hex : ∃ F G, opt F G)
      (spheres : ∀ f g, unit f g ∨ opt f g → AEMeasurable f volume ∧ AEMeasurable g volume ∧
        eLpNorm f (ENNReal.ofReal e.p) volume = 1 ∧ eLpNorm g (ENNReal.ofReal e.q) volume = 1)
      {c : ℝ} (hc : 0 < c)
      (lower : ∀ f g, unit f g →
        let M (p : ℝ) (x : E) := ‖x‖ ^ (p/2 - 1) • x
        c * sInf {r : ℝ | ∃ F G, opt F G ∧
          r = (∫ x, ‖M e.p (f x) - M e.p (F x)‖ ^ 2) +
              (∫ y, ‖M e.q (g y) - M e.q (G y)‖ ^ 2)} ≤ D f g) :
      mixed E unit opt D := by
    obtain ⟨C, hC, bound⟩ :=
      PowerUpperAll.bare_mixed_quadratic_transfer (n := n) (E := E) e.p e.q e.hp e.hq
    obtain ⟨F, G, ho⟩ := hex
    refine ⟨c/C, div_pos hc hC, ?_⟩
    intro f g hu
    obtain ⟨mf, mg, nf, ng⟩ := spheres f g (.inl hu)
    have step := (bound f g {z | opt z.1 z.2} ⟨(F, G), ho⟩ mf mg nf ng
      (fun z hz => spheres z.1 z.2 (.inr hz))).2 c (D f g) hc
    rw [pairInf, pairInf] at step
    exact step (lower f g hu)
  obtain ⟨_, _, F, G, _, h, _⟩ := bare_extremal_witness e
  obtain ⟨hR, hC⟩ := extremal_lifts e h
  obtain ⟨⟨a, _, ha, _, A⟩, ⟨b, _, hb, _, B⟩, ⟨c, _, hc, _, C⟩⟩ :=
    stability_all e
  refine ⟨transfer (UnitNonneg e) (IsBareExtremal e) _ ⟨F, G, h⟩ ?_ ha ?_,
    transfer (UnitR e) (IsBareExtremalReal e) _ ⟨F, G, hR⟩ ?_ hb ?_,
    transfer (UnitC e) (IsBareExtremalComplex e) _ ⟨_, _, hC⟩ ?_ hc ?_⟩
  · rintro f g (⟨mf, mg, _, _, nf, ng⟩ | ⟨mf, mg, _, _, nf, ng, _⟩) <;> exact ⟨mf, mg, nf, ng⟩
  · intro f g u
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    exact (A f g u).1
  · rintro f g (⟨mf, mg, nf, ng⟩ | ⟨mf, mg, nf, ng, _⟩)
    · exact ⟨mf.aemeasurable, mg.aemeasurable, nf, ng⟩
    · exact ⟨mf, mg, nf, ng⟩
  · intro f g u
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    exact (B f g u).1
  · rintro f g (⟨mf, mg, nf, ng⟩ | ⟨mf, mg, nf, ng, _⟩)
    · exact ⟨mf.aemeasurable, mg.aemeasurable, nf, ng⟩
    · exact ⟨mf, mg, nf, ng⟩
  · exact fun f g u => (C f g u).1

open private ekFactor ekFactor_nonneg ekFactor_integrable ekFactor_measurable
    ekFactor_minor spherical_riesz_eq_haar from HlsLean.Foundations.UnweightedCentering

set_option maxHeartbeats 4000000 in
/-- Strict Cauchy–Binet composition also for disjoint intervals. -/
private theorem strict_minors {E : Global.Exponents n} (S : UnweightedCentering.CenteredSolution E)
    (hα_gt : 2 < E.α) : ∀ x t y s : ℝ, x < t → y < s →
      S.G (x - s) * S.G (t - y) < S.G (x - y) * S.G (t - s) := by
  have hA : 0 < E.a - E.β := S.ids.A_pos
  have hB : 0 < E.b - E.γ := S.ids.B_pos
  obtain ⟨C_G,hCG,hconv⟩ := S.G_eq_ek_conv hα_gt.le
  have hp : 0 < E.α / 2 - 1 := by linarith
  let A := E.a - E.β
  let B := E.b - E.γ
  let p := E.α / 2 - 1
  intro x t y s hxt hys
  rw [hconv x s, hconv t y, hconv x y, hconv t s]
  -- Integrability of the single-variable convolutions `z ↦ ekFactor A p (z - u) * ekFactor B p (z - v)`
  have h1int : ∀ u v : ℝ, Integrable (fun z : ℝ => ekFactor A p (z - u) * ekFactor B p (z - v)) volume := by
    intro u v
    have hA_int : Integrable (fun z : ℝ => ekFactor A p (z - u)) volume :=
      (ekFactor_integrable hA hp.le).comp_sub_right u
    have hB_le : ∀ z, ekFactor B p (z - v) ≤ 1 := fun z => by
      unfold ekFactor; split_ifs with h
      · have h₀ : 0 ≤ 1 - exp (-2 * (z - v)) :=
          sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
        have h₁ : 1 - exp (-2 * (z - v)) ≤ 1 := sub_le_self _ (exp_pos _).le
        exact mul_le_one₀ (exp_le_one_iff.mpr (by nlinarith)) (rpow_nonneg h₀ _)
          ((rpow_le_rpow h₀ h₁ hp.le).trans_eq (one_rpow p))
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

  have hf := hf1_int.sub hf2_int
  have hg : Integrable ((f1 - f2) ∘ Prod.swap) (volume.prod volume) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hf
  have eq : Δ = (f1 - f2) + ((f1 - f2) ∘ Prod.swap) := by
    funext q
    dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_def, Prod.swap, f1, f2, Δ]
    ring
  have hD_int : Integrable Δ (volume.prod volume) := eq.symm ▸ (hf.add hg)
  have hcb : (∫ q, Δ q ∂(volume.prod volume)) =
      2 * ((∫ q, f1 q ∂(volume.prod volume)) - ∫ q, f2 q ∂(volume.prod volume)) := by
    have hswap : (∫ q, ((f1 - f2) ∘ Prod.swap) q ∂(volume.prod volume)) =
        ∫ q, (f1 - f2) q ∂(volume.prod volume) :=
      Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding _
    rw [eq, integral_add' hf hg, hswap, integral_sub' hf1_int hf2_int, two_mul]
  have hD_nn : ∀ q : ℝ × ℝ, 0 ≤ Δ q := fun ⟨z₁, z₂⟩ => by
    dsimp only [Δ]
    rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
    · exact mul_nonneg (ekFactor_minor (c := A) hp hxt hlt).1 (ekFactor_minor (c := B) hp hys hlt).1
    · rw [mul_comm (ekFactor A p (z₁ - t)), sub_self, zero_mul]
    · have h1 := (ekFactor_minor (c := A) hp hxt hgt).1
      have h2 := (ekFactor_minor (c := B) hp hys hgt).1
      nlinarith
  -- Both minors are strictly positive on this open set.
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

  rw [hcb, show (∫ q, f1 q ∂(volume.prod volume)) = _ from
    integral_prod_mul (fun z => ekFactor A p (z - x) * ekFactor B p (z - y))
      (fun z => ekFactor A p (z - t) * ekFactor B p (z - s)),
    show (∫ q, f2 q ∂(volume.prod volume)) = _ from
    integral_prod_mul (fun z => ekFactor A p (z - x) * ekFactor B p (z - s))
      (fun z => ekFactor A p (z - t) * ekFactor B p (z - y))] at hint_pos
  dsimp only [A, B, p] at hint_pos
  linarith [mul_pos (sq_pos_of_pos hCG) hint_pos]

set_option maxHeartbeats 1400000 in
/-- Proposition 17. The factorization includes the diagonal and is
independent of the choice of pole. For order two strictness holds on
overlap. For larger orders it holds for every ordered minor. -/
theorem pure_prop_17_app_tp2 (e : BareExponents n) (ha : 2 ≤ e.α) (d : X n) (hd : ‖d‖ = 1) :
    let A := e.a - e.β
    let B := e.b - e.γ
    let G := fun z : ℝ => exp (-B * max z 0 - A * max (-z) 0) *
      ∫ θ : Metric.sphere (0 : X n) 1,
        ‖d - exp (-|z|) • (θ : X n)‖ ^ (-e.lam) ∂(volume : Measure (X n)).toSphere
    let H := fun c v : ℝ =>
      if 0 < v then exp (-c * v) * (1 - exp (-2 * v)) ^ (e.α/2-1) else 0
    (∀ z, 0 < G z) ∧
    (∃ C > (0 : ℝ), ∀ t s : ℝ, G (t-s) = C * ∫ z : ℝ, H A (z-t) * H B (z-s)) ∧
    ∀ x t y s : ℝ, x < t → y < s →
      let Δ := G (x-y) * G (t-s) - G (x-s) * G (t-y)
      0 ≤ Δ ∧ (2 < e.α ∨ max x y < min t s → 0 < Δ) := by
  intro A B G H
  obtain ⟨u,v,_,_,hs,_⟩ := bare_extremal_witness e
  obtain ⟨_,S,_⟩ := HighOrderGlobal.centered_exists
    ((Bare.isBarePotentialSystem_iff_global_solves (toBare e) u v).mp hs)
  have eq : G = S.G := by
    funext z
    have key := spherical_riesz_eq_haar S.pole_norm e.lam d (exp (-|z|))
    simp only [hd, SecantSpectrum.haarKernel, one_smul] at key
    exact congrArg (fun r : ℝ => exp (-B * max z 0 - A * max (-z) 0) * r) key
  rw [eq]
  have pair := S.G_tp2_high_order ha
  refine ⟨S.G_pos_of_ge_two ha, S.G_eq_ek_conv ha, ?_⟩
  intro x t y s xt ys Δ
  refine ⟨sub_nonneg.mpr (pair.1 x t y s xt ys), ?_⟩
  rintro (gt|hov)
  · exact sub_pos.mpr (strict_minors S gt x t y s xt ys)
  · exact sub_pos.mpr (pair.2 x t y s (max_lt_iff.mp hov).1 (max_lt_iff.mp hov).2)

end HlsLean.PaperProps2
end

open Lean Elab Command in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `HlsLean.Main then
    throwError "Circular dependency on HlsLean.Main"
  let targets : Array Name := #[
    `HlsLean.PaperProps2.pure_rem_1_admissibility_necessity,
    `HlsLean.PaperProps2.pure_lem_4_5_6_and_prop_9_left_edge,
    `HlsLean.PaperProps2.pure_prop_10_sublinear_strip,
    `HlsLean.PaperProps2.pure_prop_11_bounded_idx,
    `HlsLean.PaperProps2.pure_lem_7_and_prop_12_local_const,
    `HlsLean.PaperProps2.pure_prop_13_nonradial_comp,
    `HlsLean.PaperProps2.pure_lem_8_vanishing_weights,
    `HlsLean.PaperProps2.pure_rem_2_dual_dist,
    `HlsLean.PaperProps2.pure_prop_17_app_tp2]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.map₂ do
    if let .axiomInfo _ := ci then throwError "Local postulate {n}"
    if n.getPrefix == `HlsLean.PaperProps2 && ci.isTheorem && !targets.contains n then
      throwError "Unlisted theorem {n}"
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "Forbidden postulate {ax} in {n}"
    if targets.contains n then logInfo m!"Lean.collectAxioms {n} = {deps}"
  let mut pending : Array Name := #[]
  for n in targets do
    let some (.thmInfo thm) := env.constants.map₂.find? n | throwError "Missing theorem {n}"
    pending := pending ++ thm.type.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  let mut pureCount : Nat := 0
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.getModuleIdxFor? c | throwError "Local type dependency {c}"
    let some m := env.header.moduleNames[i.toNat]? | throwError "Missing module for {c}"
    let some ci := env.find? c | throwError "Unknown constant {c}"
    pending := pending ++ ci.type.getUsedConstants
    if (`Init).isPrefixOf m || (`Mathlib).isPrefixOf m then continue
    unless m == `HlsLean.PureBareDefinitions && (`HlsLean.PureBare).isPrefixOf (privateToUserName c) do
      throwError "Forbidden type dependency {c} from {m}"
    pureCount := pureCount + 1
    if let some body := ci.value? (allowOpaque := true) then
      pending := pending ++ body.getUsedConstants
    match ci with
    | .axiomInfo _ => throwError "Dictionary postulate {c}"
    | .inductInfo ind =>
      pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
      if isStructure env c then
        for field in getStructureFields env c do
          let some proj := getProjFnForField? env c field
            | throwError "Missing projection {c}.{field}"
          pending := pending.push proj
    | .ctorInfo ctor => pending := pending.push ctor.induct
    | .recInfo recInfo =>
      pending := pending ++ recInfo.all.toArray
      for rule in recInfo.rules do
        pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"PASS {targets.size} signatures, {seen.size} constants ({pureCount} PureBare), 0 type leaks, 0 local postulates."
