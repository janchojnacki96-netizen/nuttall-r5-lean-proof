import Nuttall.DeficitICauchyNativeExteriorRaySequence

/-! The actual ray parents keep the single common sequence. On the
other literal native cells, ordinary physical normal traces may be
restricted to that sequence without changing rows or signs. This is
only the two trace hypotheses of the literal native D9 theorem. -/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 1100000 in
theorem d8StoppedArc_sameSequence_traceInputs_of_rays_ordinary
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (H : ℂ → D8Row)
    (Hplus Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (r : Bool → Bool → ℝ → D8Row) (Δ : Bool → ℝ → D8JumpMatrix) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let e := fun i : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind i.1
    let ir := d8NativeExteriorRayIndex E M R
    let K (j : Bool) := if j then Hplus else Hminus
    let Z (τ h : ℝ) (i : D8StoppedArcIndex E M R) (s : ℝ) :=
      (A i).point s+((((e i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
    D8ExteriorNativeSequence (fun tip => A (ir tip)) (fun tip => e (ir tip)) H κ r Δ →
    (∀ tip j, K j (ir tip) = r tip j) →
    (∀ i, (∀ tip, i ≠ ir tip) → ∀ j (m : Fin 2), ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun h => (H (Z (physicalMellinBankSign j) h i s)).ofLp m)
        (𝓝[>] (0:ℝ)) (𝓝 ((K j i s).ofLp m))) →
    (∀ i (m : Fin 2), ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun n => (H (Z 1 (κ n) i s)).ofLp m) atTop (𝓝 ((Hplus i s).ofLp m))) ∧
    (∀ i (m : Fin 2), ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun n => (H (Z (-1) (κ n) i s)).ofLp m) atTop (𝓝 ((Hminus i s).ofLp m))) := by
  intro A e ir K Z hRays hRows hOrd
  have hAll (i : D8StoppedArcIndex E M R) (j : Bool) (m : Fin 2) :
      ∀ᵐ s ∂volume.restrict (A i).support,
        Tendsto (fun n => (H (Z (physicalMellinBankSign j) (κ n) i s)).ofLp m)
          atTop (𝓝 ((K j i s).ofLp m)) := by
    by_cases hr : ∃ tip, i = ir tip
    · obtain ⟨tip,hi⟩ := hr
      subst i
      rw [hRows tip j]
      exact hRays.normal tip j m
    · exact (hOrd i (fun tip hi => hr ⟨tip,hi⟩) j m).mono fun _ hs => hs.comp hκ
  exact ⟨fun i m => hAll i true m,fun i m => hAll i false m⟩

end Nuttall.DeficitI
