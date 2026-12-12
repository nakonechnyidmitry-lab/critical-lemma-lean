import Scout3.OrderedSVD
import Scout3.NormPower
import Scout3.RealKernel
import Scout3.PdeSpectral
import Scout3.PdeAdjoint
import Scout3.MinMax
import Scout3.RieszKolmogorov
import Scout3.Plane
import Scout3.PhysParam
import Scout3.Bridges
import HlsLean.GlobalUniqueness

/-! Direct integration with the project's kernel predicate and a smooth integral corollary. -/
open MeasureTheory
open scoped ContDiff
namespace Scout3

theorem kernel {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    {K : ℝ → ℝ → ℝ} (hk : MemLp (Function.uncurry K) 2 (μ.prod ν)) :
    IsCompactOperator (Scout3HS.L2KernelOp hk) ∧
    HlsLean.Riesz.Represents (Scout3HS.L2KernelOp hk) K :=
  Scout3HS.compact_represents hk

universe u
theorem contDiffOn_integral_infty {P α F : Type u}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure α) {U : Set P} (hU : IsOpen U) (H : P → α → F)
    (hs : ∀ a, ContDiff ℝ ∞ (fun p => H p a))
    (hm : ∀ k : ℕ, ∀ p, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (fun q => H q a) p) μ)
    (hb : ∀ k : ℕ, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ a ∂μ, ∀ p ∈ U, ‖iteratedFDeriv ℝ k (fun q => H q a) p‖ ≤ b a) :
    ContDiffOn ℝ ∞ (fun p => ∫ a, H p a ∂μ) U :=
  contDiffOn_infty.mpr fun n =>
    ParametricIntegral.contDiffOn_integral μ hU n F H (fun a => contDiff_infty.mp (hs a) n)
      (fun k _ => hm k) (fun k _ => hb k)
end Scout3
