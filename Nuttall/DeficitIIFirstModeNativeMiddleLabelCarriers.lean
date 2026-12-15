import Nuttall.DeficitIIFirstModeNativeMiddlePairClearance
import Nuttall.DeficitICauchyActualStoppedLipSources
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped ComplexConjugate
noncomputable section

/-- Recover exactly the C106 central/splice graph inputs from the
existing labelled cover of the same stop.  The upper windows in the
Part I receipt use the conjugated coordinate, not the physical height. -/
theorem c107_middle_carriers_from_stopped_labels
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
    (∀ right, (stop.N right (.inr none)).closedSource =
      graphPoint (fun y => χ y+sideSign right*ρ) ''
        Icc (c64CentralLo stop) (c64CentralHi stop)) ∧
    (∀ right tip, (stop.N right (.inr (some tip))).closedSource =
      graphPoint (g right tip) '' Icc (c73SpliceLo stop tip) (c73SpliceHi stop tip)) := by
  let z := -((stop.Q.t₀:ℝ):ℂ)
  have hc : conj z = z := by simp [z]
  have him : (d8ConjugateChartFn (stop.E true).chart.Z z).im =
      -((stop.E true).chart.Z z).im := by
    change (conj ((stop.E true).chart.Z (conj z))).im = _
    rw [hc,Complex.conj_im]
  have hU₀ :
      -((d8ConjugateChartFn (stop.E true).chart.Z z).im+4*d8AxisFixedWidth stop.Q) =
        c64CentralHi stop := by
    rw [him]
    unfold c64CentralHi
    dsimp [z]
    ring
  have hU₁ :
      -((d8ConjugateChartFn (stop.E true).chart.Z z).im+d8AxisFixedWidth stop.Q) =
        c73SpliceHi stop true := by
    rw [him]
    simp only [c73SpliceHi,ite_true]
    dsimp [z]
    ring
  constructor
  · intro right
    change _ = graphPoint (fun y => χ y+sideSign right*ρ) ''
      Icc (c64CentralLo stop) (c64CentralHi stop)
    simpa only [c64CentralLo,← hU₀,z] using (hLabel right).centralMiddle
  · intro right tip
    cases tip
    · simpa only [c73SpliceLo,c73SpliceHi,Bool.false_eq_true,ite_false,c64CentralLo]
        using (hLabel right).lowerMiddle
    · simpa only [c73SpliceLo,ite_true,← hU₀,← hU₁,z] using (hLabel right).upperMiddle

end
end Nuttall.DeficitII
