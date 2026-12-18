import Nuttall.DeficitIIFirstModeD9NativeBankLp

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- Probe samples may hit exceptional points at finitely many indices.
Pad by zero outside the measurable good set and take the same bank
limit. This uses continuity only on the good set. -/
theorem firstMode_native_bank_aestronglyMeasurable_of_good_probes
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ : ℝ) (κ : ℕ → ℝ)
    (H : ℂ → D8Row) (B : ℝ → D8Row) (good : Set ℂ)
    (hGood : MeasurableSet good) (hH : ContinuousOn H good) :
    let S := (firstModeNativeSource G i).support
    let μ := (volume : Measure ℝ).restrict S
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    (∀ n, ContinuousOn (P n) S) →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good) →
    (∀ k : Fin 2, ∀ᵐ s ∂μ,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k))) →
    AEStronglyMeasurable B μ := by
  classical
  intro S μ P hP hMiss hCoord
  have hS : MeasurableSet S := (firstModeNativeSource G i).support_measurable
  let Q : ℕ → ℝ → ℂ := fun n => S.piecewise (P n) (fun _ => 0)
  have hQ (n : ℕ) : Measurable (Q n) :=
    (hP n).measurable_piecewise continuousOn_const hS
  let H₀ : ℂ → D8Row := good.piecewise H (fun _ => 0)
  have hH₀ : Measurable H₀ := hH.measurable_piecewise continuousOn_const hGood
  have hSample (n : ℕ) : AEStronglyMeasurable (fun s => H₀ (Q n s)) μ :=
    (hH₀.comp (hQ n)).aestronglyMeasurable
  apply aestronglyMeasurable_of_tendsto_ae atTop hSample
  have hSS : ∀ᵐ s ∂μ, s∈S := ae_restrict_mem hS
  have hAll : ∀ᵐ s ∂μ, ∀ k : Fin 2,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k)) :=
    ae_all_iff.mpr hCoord
  filter_upwards [hSS,hMiss,hAll] with s hs hms hlim
  have hProd : Tendsto (fun n => (H (P n s)).ofLp) atTop (𝓝 ((B s).ofLp)) :=
    tendsto_pi_nhds.mpr hlim
  have hL : Tendsto (fun n => H (P n s)) atTop (𝓝 (B s)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hProd
  apply hL.congr'
  filter_upwards [hms] with n hn
  simp [H₀,Q,Set.piecewise,hs,hn]

end
end Nuttall.DeficitII
