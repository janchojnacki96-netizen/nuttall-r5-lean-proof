import Nuttall.DeficitIIFirstModeFiniteHeightOfCertifiedTurns
import Nuttall.DeficitIIFirstModeNativeMiddleParentGraphs
import Nuttall.DeficitIIFirstModeLabelledParallelParentGraphs

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar EndpointPositivity
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.TruncatedDeformation
open scoped Topology
noncomputable section

/-- Finite-height pullbacks on the exact native contour. The central,
splice and parallel graph hypotheses of B200 are recovered directly
from the labelled cover of the same stop. -/
theorem firstMode_stopped_native_finite_height_of_labelled_cover
    (stop : D10ActualStoppedContour)
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hER : ∀ tip, 0 < (stop.E tip).chart.R)
    (hTip : (stop.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hOut : ∀ tip : Bool, (stop.E tip).o = if tip then I else -I)
    (hStop : ∀ tip k, ((stop.E tip).collar k).stop < (stop.E tip).chart.R)
    {ρ : ℝ} {a : Bool → ℂ}
    {F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (a tip) (F tip)
      stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (a tip) (fun z => F tip (z-a tip)) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hSame : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hU : (D true).Z = U.Z) (hL : (D false).Z = L.Z)
    (side : Bool → Bool → Bool)
    (hρ : 0 < ρ) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hdlo : ∀ tip, 0 < dlo tip) (hdhi : ∀ tip, 0 < dhi tip)
    (hCap : 2*(stop.Q.C₁*ρ) < stop.Q.S)
    (hRadial : ∀ bank tip, (stop.R bank (Sum.inl (tip,false))).StoppedRadialLiteral
      (D tip) (side bank tip) false ρ stop.Q.c₁ stop.Q.C₁ (2*(stop.Q.C₁*ρ)))
    (hTips : ∀ tip, (stop.E tip).chart.tip = a tip)
    (χ : ℝ → ℝ) (g : Bool → Bool → ℝ → ℝ)
    (stopL stopU : Bool → ℝ)
    (hStopL : ∀ bank, stopL bank ≤ stop.Q.upper)
    (hStopU : ∀ bank, stopU bank ≤ stop.Q.upper)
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
        (yL+ω) (yL+4*ω) (-(yU+4*ω)) (-(yU+ω)))
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E stop.N stop.R)
    ∀ j, ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite := by
  have C' (tip : Bool) : Chart stop.Q (stop.E tip).chart.tip
      (fun z => F tip (z-a tip)) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (D tip).Z₁ (if tip then 1 else -1) := by
    rw [hTips tip,hSame tip]
    exact C tip
  have hp := firstMode_stopped_labelled_parallel_parent_graphs stop ρ χ g stopL stopU
    C' hρ hSmall hStopL hStopU hLabel
  have hm := firstMode_stopped_native_middle_parent_graphs stop ρ χ g stopL stopU hLabel
  exact firstMode_stopped_native_finite_height_of_certified_turns S stop.E stop.N stop.R
    U L he heSmall hbudget hER hTip hsu hsl hrl hOut hStop stop.Q D C hSame hU hL
    side hρ hSmall hdlo hdhi hCap hRadial hLevels hp hm

end
end Nuttall.DeficitII
