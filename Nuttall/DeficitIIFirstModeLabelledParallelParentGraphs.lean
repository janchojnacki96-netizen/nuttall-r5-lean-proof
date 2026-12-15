import Nuttall.DeficitIIFirstModeNativeParallelParentGraph
import Nuttall.DeficitICauchyActualStoppedLipSources
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped ComplexConjugate
noncomputable section

/-- B200's parallel parent hypothesis comes from the same labelled cover
and signed charts, for both physical endpoints and both banks. -/
theorem firstMode_stopped_labelled_parallel_parent_graphs
    (stop : D10ActualStoppedContour)
    (ρ : ℝ) (χ : ℝ → ℝ) (g : Bool → Bool → ℝ → ℝ)
    (stopL stopU : Bool → ℝ)
    {F F₁ F₂ Z₁ : Bool → ℂ → ℂ}
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (if tip then 1 else -1))
    (hρ : 0 < ρ) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hL : ∀ bank, stopL bank ≤ stop.Q.upper)
    (hU : ∀ bank, stopU bank ≤ stop.Q.upper)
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
    ∀ (bank tip : Bool), ∃ x : ℝ → ℝ,
      ∀ w ∈ (d8StoppedContourSource stop.E stop.N
        (Sum.inr (bank,(Sum.inl (tip,true) : D8StoppedLipParent)))).closedSource,
        w.re = x w.im := by
  have hTop : stop.Q.upper < stop.Q.S := by
    unfold Scales.upper
    linarith only [stop.Q.t₁_lt_S]
  intro bank tip
  cases tip
  · exact firstMode_stopped_native_parallel_parent_graph (C false)
      (stop.N bank (.inl (false,true))) (endpointLensUpper false bank)
      hρ hSmall ((hL bank).trans hTop.le) (hLabel bank).lowerParallel
  · exact firstMode_stopped_native_parallel_parent_graph (C true)
      (stop.N bank (.inl (true,true))) (endpointLensUpper true bank)
      hρ hSmall ((hU bank).trans hTop.le) (hLabel bank).upperParallel

end
end Nuttall.DeficitII
