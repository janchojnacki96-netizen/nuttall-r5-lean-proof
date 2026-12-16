import Nuttall.DeficitIIFirstModeD9TraceSequence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- On one exact native source, the square-integrability receipt for a
bank follows from measurable samples of the same probed row and an
eventual norm bound on those samples. No replacement trace is chosen. -/
theorem firstMode_native_bank_memLp_of_bounded_probes
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ : ℝ) (κ : ℕ → ℝ)
    (H : ℂ → D8Row) (B : ℝ → D8Row) (M : ℝ)
    (hCompact : IsCompact (firstModeNativeSource G i).support) :
    let μ := (volume : Measure ℝ).restrict (firstModeNativeSource G i).support
    let P := fun (n : ℕ) (s : ℝ) => H (d10StoppedProbe circle kind τ (κ n) i s)
    (∀ n, AEStronglyMeasurable (P n) μ) →
    (∀ k : Fin 2, ∀ᵐ s ∂μ, Tendsto (fun n => (P n s).ofLp k)
      atTop (𝓝 ((B s).ofLp k))) →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, ‖P n s‖ ≤ M) →
    MemLp B 2 μ := by
  intro μ P hMeas hCoord hBound
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hCompact.measure_lt_top.ne
  have hLimit : ∀ᵐ s ∂μ, Tendsto (fun n => P n s) atTop (𝓝 (B s)) := by
    have hc : ∀ᵐ s ∂μ, ∀ k : Fin 2, Tendsto (fun n => (P n s).ofLp k)
        atTop (𝓝 ((B s).ofLp k)) := ae_all_iff.mpr hCoord
    filter_upwards [hc] with s hs
    have hProd : Tendsto (fun n => (P n s).ofLp) atTop (𝓝 ((B s).ofLp)) :=
      tendsto_pi_nhds.mpr hs
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hProd)
  have hM : AEStronglyMeasurable B μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hMeas hLimit
  apply MemLp.of_bound hM M
  filter_upwards [hLimit,hBound] with s hs hMs
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hs) hMs

end
end Nuttall.DeficitII
