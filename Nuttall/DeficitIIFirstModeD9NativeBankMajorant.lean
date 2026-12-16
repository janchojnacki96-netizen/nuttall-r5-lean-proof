import Nuttall.DeficitIIFirstModeD9NativeBankMeasurable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- At every displacement the exact stopped probe is measurable, using
the point and tangent of its indexed physical source, including rays. -/
theorem firstMode_stopped_probe_measurable
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ t : ℝ) :
    Measurable (d10StoppedProbe circle kind τ t i) := by
  let A := firstModeNativeSource G i
  have hp := A.point_measurable
  have ht := A.tangent_measurable
  exact hp.add (measurable_const.mul ht)

/-- Same normal-bank limit and its square integrability on an arbitrary
native source, without compact support or finite measure. The majorant
can decay on a ray. No measurability of H on the exceptional set is used. -/
theorem firstMode_native_bank_memLp_of_good_probes_and_majorant
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ : ℝ) (κ : ℕ → ℝ)
    (H : ℂ → D8Row) (B : ℝ → D8Row) (good : Set ℂ)
    (hGood : MeasurableSet good) (hH : ContinuousOn H good) (g : ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (firstModeNativeSource G i).support
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good) →
    (∀ k : Fin 2, ∀ᵐ s ∂μ,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k))) →
    MemLp g 2 μ →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, ‖H (P n s)‖ ≤ ‖g s‖) →
    MemLp B 2 μ := by
  classical
  intro μ P hMiss hCoord hg hBound
  let H₀ : ℂ → D8Row := good.piecewise H (fun _ => 0)
  have hH₀ : Measurable H₀ := hH.measurable_piecewise continuousOn_const hGood
  have hSample (n : ℕ) : AEStronglyMeasurable (fun s => H₀ (P n s)) μ :=
    (hH₀.comp (firstMode_stopped_probe_measurable G circle kind i τ (κ n))).aestronglyMeasurable
  have hAll : ∀ᵐ s ∂μ, ∀ k : Fin 2,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k)) :=
    ae_all_iff.mpr hCoord
  have hLim : ∀ᵐ s ∂μ, Tendsto (fun n => H (P n s)) atTop (𝓝 (B s)) := by
    filter_upwards [hAll] with s hlim
    have hProd : Tendsto (fun n => (H (P n s)).ofLp) atTop (𝓝 ((B s).ofLp)) :=
      tendsto_pi_nhds.mpr hlim
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hProd
  have hLim₀ : ∀ᵐ s ∂μ, Tendsto (fun n => H₀ (P n s)) atTop (𝓝 (B s)) := by
    filter_upwards [hLim,hMiss] with s hs hms
    apply hs.congr'
    filter_upwards [hms] with n hn
    simp [H₀,Set.piecewise,hn]
  have hB := aestronglyMeasurable_of_tendsto_ae atTop hSample hLim₀
  apply hg.of_le hB
  filter_upwards [hLim,hBound] with s hs hMs
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hs) hMs

end
end Nuttall.DeficitII
