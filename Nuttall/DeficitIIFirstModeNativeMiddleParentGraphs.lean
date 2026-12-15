import Nuttall.DeficitIIFirstModeNativeMiddleLabelCarriers
import Nuttall.DeficitICauchyActualStoppedLipSources
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped ComplexConjugate
noncomputable section

/-- The other parent graph input of B200 follows from the actual
labelled cover. No new graph, subdivision, or choice of endpoint is made. -/
theorem firstMode_stopped_native_middle_parent_graphs
    (stop : D10ActualStoppedContour)
    (ρ : ℝ) (χ : ℝ → ℝ) (g : Bool → Bool → ℝ → ℝ)
    (stopL stopU : Bool → ℝ)
    (hLabel : ∀ right,
      let q := stop.Q
      let ω := d8AxisFixedWidth q
      let ZL := (stop.E false).chart.Z
      let ZU := (stop.E true).chart.Z
      let yL := (ZL (-(q.t₀:ℂ))).im
      let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
      D8StoppedLipLabelCarriers (stop.N right) ZL ZU ρ q.c₁ q.C₁
        (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
        (g right false) (fun y => χ y+sideSign right*ρ) (g right true)
        (yL+ω) (yL+4*ω) (-(yU+4*ω)) (-(yU+ω))) :
    ∀ (bank : Bool) (k : Option Bool), ∃ x : ℝ → ℝ,
      ∀ w ∈ (d8StoppedContourSource stop.E stop.N
        (Sum.inr (bank,(Sum.inr k : D8StoppedLipParent)))).closedSource,
        w.re = x w.im := by
  obtain ⟨hCentral,hSplice⟩ :=
    c107_middle_carriers_from_stopped_labels stop ρ χ g stopL stopU hLabel
  intro bank k
  cases k with
  | none =>
      refine ⟨fun y => χ y+sideSign bank*ρ,?_⟩
      intro w hw
      change w ∈ (stop.N bank (.inr none)).closedSource at hw
      rw [hCentral bank] at hw
      obtain ⟨y,_,rfl⟩ := hw
      simp [graphPoint,cartPoint]
  | some tip =>
      refine ⟨g bank tip,?_⟩
      intro w hw
      change w ∈ (stop.N bank (.inr (some tip))).closedSource at hw
      rw [hSplice bank tip] at hw
      obtain ⟨y,_,rfl⟩ := hw
      simp [graphPoint,cartPoint]

end
end Nuttall.DeficitII
