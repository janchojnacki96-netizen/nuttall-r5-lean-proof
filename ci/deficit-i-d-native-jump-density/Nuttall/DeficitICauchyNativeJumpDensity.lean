import Nuttall.DeficitICauchyBoundaryEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Form the literal homogeneous jump density on the same native
arclength supports, not merely an abstract L² row. The physical minus
trace is in L² and the physical matrix jump is essentially bounded.
The reverse pair of hypotheses also suffices, but is not needed here. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator

namespace Nuttall.DeficitI

theorem d8JumpDensity_memLp {S : Set ℝ} (H : ℝ → D8Row)
    (Δ : ℝ → D8JumpMatrix) {δ : ℝ}
    (hH : MemLp H 2 ((volume : Measure ℝ).restrict S))
    (hΔ : ∀ᵐ s ∂volume.restrict S, ‖Δ s‖ ≤ δ)
    (hMeas : AEStronglyMeasurable (fun s => d8RowMul (H s) (Δ s)) (volume.restrict S)) :
    MemLp (fun s => d8RowMul (H s) (Δ s)) 2 (volume.restrict S) := by
  refine (hH.norm.const_mul (Real.sqrt 2*δ)).mono' hMeas ?_
  exact hΔ.mono fun s hs => d8_row_mul_norm_le_of_bound (H s) (Δ s) δ hs

theorem d8Exists_nativePaddedJumpDensity
    {ι : Type*} [Fintype ι] (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i))
    (H : ι → ℝ → D8Row) (Δ : ι → ℝ → D8JumpMatrix) {δ : ℝ}
    (hH : ∀ i, MemLp (H i) 2 ((volume : Measure ℝ).restrict (S i)))
    (hΔ : ∀ i, ∀ᵐ s ∂volume.restrict (S i), ‖Δ i s‖ ≤ δ)
    (hMeas : ∀ i, AEStronglyMeasurable (fun s => d8RowMul (H i s) (Δ i s))
      (volume.restrict (S i))) :
    ∃ g : D8TraceRows ι (Fin 2),
      (∀ i, (g.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (S i).indicator (fun s => d8RowMul (H i s) (Δ i s))) ∧
      (∀ i k, ((d8TraceRowCoordinate g k).ofLp i : ℝ → ℂ) =ᵐ[volume]
        (S i).indicator (fun s => (d8RowMul (H i s) (Δ i s)).ofLp k)) ∧
      (∀ i k, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S i →
        ((d8TraceRowCoordinate g k).ofLp i) s = 0) := by
  let f (i : ι) := (S i).indicator (fun s => d8RowMul (H i s) (Δ i s))
  have hf (i : ι) : MemLp (f i) 2 (volume : Measure ℝ) :=
    (memLp_indicator_iff_restrict (hS i).nullMeasurableSet).2
      (d8JumpDensity_memLp (H i) (Δ i) (hH i) (hΔ i) (hMeas i))
  let g : D8TraceRows ι (Fin 2) := WithLp.toLp 2 (fun i => (hf i).toLp (f i))
  have hg (i : ι) : (g.ofLp i : ℝ → D8Row) =ᵐ[volume] f i := (hf i).coeFn_toLp
  have hc (i : ι) (k : Fin 2) : ((d8TraceRowCoordinate g k).ofLp i : ℝ → ℂ) =ᵐ[volume]
      (S i).indicator (fun s => (d8RowMul (H i s) (Δ i s)).ofLp k) := by
    have h := d8LpRowCoordinate_ae (g.ofLp i) k
    filter_upwards [h,hg i] with s hs hp
    change ((d8TraceRowCoordinate g k).ofLp i) s =
      (S i).indicator (fun s => (d8RowMul (H i s) (Δ i s)).ofLp k) s
    rw [show ((d8TraceRowCoordinate g k).ofLp i) s = (g.ofLp i s).ofLp k from hs,hp]
    by_cases hx : s ∈ S i
    · simp only [f,indicator_of_mem hx]
    · simp only [f,indicator_of_notMem hx]
      rfl
  exact ⟨g,hg,hc,fun i k => (hc i k).mono fun s hs hn => hs.trans (indicator_of_notMem hn _)⟩

theorem CauchyAnalyticSource.apply_eq_literalDensity
    (A : CauchyAnalyticSource) (σ : ℂ) (f : CauchyArcL2) (v : ℝ → ℂ)
    (h : (f : ℝ → ℂ) =ᵐ[volume] A.support.indicator v) (z : ℂ) :
    A.apply σ f z =
      ∫ t in A.support, (cauchyArcCauchyScale σ * (A.tangent t/(A.point t-z))) * v t := by
  unfold CauchyAnalyticSource.apply
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem A.support_measurable] with s hs hmem
  rw [hs,indicator_of_mem hmem]

end Nuttall.DeficitI
