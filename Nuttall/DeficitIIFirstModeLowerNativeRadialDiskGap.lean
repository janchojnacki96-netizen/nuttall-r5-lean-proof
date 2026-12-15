import Nuttall.DeficitIIFirstModeUpperNativeDiskGap
import Nuttall.DeficitIIFirstModeLowerParallelTestBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

/-- Produce the other two C103 native inputs at the upper saddle,
by retaining the actual lower radial parents, collar and tip. -/
theorem c105_lower_native_short_and_parallel_closed_gap
    (stop : D10ActualStoppedContour)
    {e lam dlo dhi : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    (turnCut parallelCut : Bool → ℝ) (circle : Bool → ℝ)
    {FL Fc₁ Fc₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate
      (stop.E false).chart.tip FL stop.Q.R stop.Q.S dlo dhi stop.Q.K)
    (C : Chart stop.Q (stop.E false).chart.tip
      (stop.F false) Fc₁ Fc₂ D.Z D.Z₁ (-1))
    (he : 0 < e) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hRadius : (stop.E false).ρ = e^8)
    (hTip : (stop.E false).chart.tip = cartPoint S.a (-S.b))
    (hChartZ : (stop.E false).chart.Z = D.Z)
    (hCE : (stop.E false).C = max 1 ((9/8:ℝ)*‖D.Z₁ 0‖*stop.Q.C₁))
    (hCollarStop : ∀ j, ((stop.E false).collar j).stop = stop.Q.C₁*e^8)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hDepth : stop.Q.V*stop.Q.S ≤ S.b)
    (hCutTurn : ∀ right, turnCut right ∈ Icc (2*(stop.Q.C₁*e^8)) stop.Q.upper)
    (hCutPar : ∀ right, parallelCut right ∈ Icc (2*(stop.Q.C₁*e^8)) stop.Q.upper)
    (hTurn : ∀ right, (stop.R right (.inl (false,false))).StoppedRadialLiteral
      D (endpointLensUpper false right) false (stop.E false).ρ stop.Q.c₁ stop.Q.C₁ (turnCut right))
    (hPar : ∀ right, (stop.R right (.inl (false,true))).StoppedRadialLiteral
      D (endpointLensUpper false right) true (stop.E false).ρ stop.Q.c₁ stop.Q.C₁ (parallelCut right))
    (hRoom : (3/2:ℝ) ≤ S.b ∧ S.b ≤ (c18W S.a S.b z).im ∧
      2*stop.Q.V*stop.Q.C₁*e^8 ≤ 1) :
    let A := d10StoppedSource stop.E stop.N stop.R
    let w := c18W S.a S.b z
    (∀ (j : C74FamilyIndex stop .lowerShort) v,
      v ∈ (A (c74NativeIndex stop .lowerShort j)).closedSource → 2 ≤ ‖v-w‖) ∧
    (∀ (j : C74FamilyIndex stop .lowerParallel) v,
      v ∈ (A (c74NativeIndex stop .lowerParallel j)).closedSource → S.b ≤ ‖v-w‖) := by
  intro A w
  have hS := c71_native_lower_short_geometry stop S z turnCut D C he hdlo hdhi
    hRadius hTip hChartZ hCE hCollarStop hSmall hCutTurn hTurn hRoom
  have hP := c72_native_lower_parallel_test_budget stop S z parallelCut circle D C he hdlo hdhi
    hRadius hTip hSmall hDepth hCutPar hPar ⟨hRoom.1,hRoom.2.1⟩
  exact ⟨hS.2.2.2.2.1,hP.2.2.1⟩

end
end Nuttall.DeficitII
