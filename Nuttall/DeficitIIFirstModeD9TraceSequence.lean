import Nuttall.DeficitIIFirstModeAugmentedD9Data

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- All bank limits on the literal native probes can be restricted to
one common positive sequence without changing their signed traces. -/
theorem firstMode_d9_bank_limits_on_one_sequence
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (H : ℂ → D8Row)
    (Hplus Hminus : FirstModeArc G → ℝ → D8Row)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (hTrace : ∀ i, ∀ᵐ s ∂volume.restrict (firstModeNativeSource G i).support,
      ∀ k : Fin 2,
        Tendsto (fun v => (H (d10StoppedProbe circle kind 1 v i s)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Hplus i s).ofLp k)) ∧
        Tendsto (fun v => (H (d10StoppedProbe circle kind (-1) v i s)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Hminus i s).ofLp k))) :
    (∀ i (k : Fin 2), ∀ᵐ s ∂volume.restrict (firstModeNativeSource G i).support,
      Tendsto (fun n => (H (d10StoppedProbe circle kind 1 (κ n) i s)).ofLp k)
        atTop (𝓝 ((Hplus i s).ofLp k))) ∧
    (∀ i (k : Fin 2), ∀ᵐ s ∂volume.restrict (firstModeNativeSource G i).support,
      Tendsto (fun n => (H (d10StoppedProbe circle kind (-1) (κ n) i s)).ofLp k)
        atTop (𝓝 ((Hminus i s).ofLp k))) := by
  constructor
  · intro i k
    exact (hTrace i).mono (fun s hs => (hs k).1.comp hκ)
  · intro i k
    exact (hTrace i).mono (fun s hs => (hs k).2.comp hκ)

end
end Nuttall.DeficitII
