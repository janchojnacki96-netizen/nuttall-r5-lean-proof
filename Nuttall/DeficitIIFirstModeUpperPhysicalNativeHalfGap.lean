import Nuttall.DeficitIIFirstModeUpperNativeRadialDiskGap
import Nuttall.DeficitIIFirstModeLowerNativeRadialDiskGap
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

/-- All-family physical half-gap with no a priori gap hypotheses.
The geometric inputs specify the literal parents of this stop,
including their original collars, trims, and graph carriers. -/
theorem c106_upper_physical_native_half_gap
    (stop : D10ActualStoppedContour)
    {e lam B ulo uhi llo lhi : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    (circle : Bool → ℝ) (χ : ℝ → ℝ) (g : Bool → Bool → ℝ → ℝ)
    (ut up lt lp : Bool → ℝ)
    {FU FL Fu₁ Fu₂ Fl₁ Fl₂ : ℂ → ℂ}
    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU stop.Q.R stop.Q.S ulo uhi stop.Q.K)
    (D : PhysicalEndpointInverseCertificate
      (stop.E false).chart.tip FL stop.Q.R stop.Q.S llo lhi stop.Q.K)
    (CU : Chart stop.Q (stop.E true).chart.tip
      (stop.F true) Fu₁ Fu₂ U.Z U.Z₁ 1)
    (CD : Chart stop.Q (stop.E false).chart.tip
      (stop.F false) Fl₁ Fl₂ D.Z D.Z₁ (-1))
    (he : 0 < e) (hB : 0 < B) (hε : e ≤ 1/48)
    (hulo : 0 < ulo) (huhi : 0 < uhi) (hllo : 0 < llo) (hlhi : 0 < lhi)
    (hRadius : ∀ tip, (stop.E tip).ρ = e^8)
    (hTip : ∀ tip, (stop.E tip).chart.tip = cartPoint S.a (if tip then S.b else -S.b))
    (hOut : ∀ tip, (stop.E tip).o = if tip then I else -I)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (hρadm : e^8 ∈ Ioc 0 stop.Q.ρmax)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hChartR : (stop.E true).chart.R = stop.Q.S)
    (hUZ : (stop.E true).chart.Z = U.Z)
    (hDZ : (stop.E false).chart.Z = D.Z)
    (hUC : (stop.E true).C = max 1 ((9/8:ℝ)*‖U.Z₁ 0‖*stop.Q.C₁))
    (hDC : (stop.E false).C = max 1 ((9/8:ℝ)*‖D.Z₁ 0‖*stop.Q.C₁))
    (hCollarStop : ∀ tip j, ((stop.E tip).collar j).stop = stop.Q.C₁*e^8)
    (hUT : ∀ right, (stop.R right (.inl (true,false))).StoppedRadialLiteral
      U (endpointLensUpper true right) false (stop.E true).ρ stop.Q.c₁ stop.Q.C₁ (ut right))
    (hUP : ∀ right, (stop.R right (.inl (true,true))).StoppedRadialLiteral
      U (endpointLensUpper true right) true (stop.E true).ρ stop.Q.c₁ stop.Q.C₁ (up right))
    (hLT : ∀ right, (stop.R right (.inl (false,false))).StoppedRadialLiteral
      D (endpointLensUpper false right) false (stop.E false).ρ stop.Q.c₁ stop.Q.C₁ (lt right))
    (hLP : ∀ right, (stop.R right (.inl (false,true))).StoppedRadialLiteral
      D (endpointLensUpper false right) true (stop.E false).ρ stop.Q.c₁ stop.Q.C₁ (lp right))
    (hUPlo : ∀ right, 2*(stop.Q.C₁*e^8) ≤ up right)
    (hUPhi : ∀ right, up right < stop.Q.S)
    (hLTcut : ∀ right, lt right ∈ Icc (2*(stop.Q.C₁*e^8)) stop.Q.upper)
    (hLPcut : ∀ right, lp right ∈ Icc (2*(stop.Q.C₁*e^8)) stop.Q.upper)
    (hDepth : stop.Q.V*stop.Q.S ≤ S.b)
    (hb : (3/2:ℝ) ≤ S.b)
    (hRoom : 2*stop.Q.V*stop.Q.C₁*e^8 ≤ 1)
    (hRe : (3/2:ℝ)*B^2*e^3 ≤ (c18W S.a S.b z).re-S.a)
    (hIm : (5/7:ℝ)*B^2*e^2 ≤ (c18W S.a S.b z).im-S.b)
    (hScale : 2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4)
    (hCircleSmall : e^8 ≤ (B^2/2)*e^3)
    (hSmallL : B^2*e^3/2 ≤ min 2 S.b)
    (hLower : -S.b ≤ ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ S.b)
    (hOrder : c64CentralLo stop ≤ c64CentralHi stop)
    (hCentral : ∀ right, (stop.N right (.inr none)).closedSource =
      graphPoint (fun y => χ y+sideSign right*e^8) ''
        Icc (c64CentralLo stop) (c64CentralHi stop))
    (hSplice : ∀ right tip, (stop.N right (.inr (some tip))).closedSource =
      graphPoint (g right tip) '' Icc (c73SpliceLo stop tip) (c73SpliceHi stop tip)) :
    let A := d10StoppedSource stop.E stop.N stop.R
    let w := c18W S.a S.b z
    ∀ i t, t ∈ (A i).support → 2*(B^2*e^3/4) ≤ ‖(A i).point t-w‖ := by
  intro A w
  have hn : 0 ≤ B^2*e^2 := by positivity
  have hVert : (B^2/2)*e^2 ≤ w.im-S.b := by nlinarith only [hn,hIm]
  have hw : S.b ≤ w.im := by linarith only [hn,hIm]
  have hu : (stop.E true).chart.tip = cartPoint S.a S.b := hTip true
  have hd : (stop.E false).chart.tip = cartPoint S.a (-S.b) := hTip false
  have ha (tip : Bool) : (stop.E tip).chart.tip.re = S.a := by rw [hTip,cartPoint_re]
  have hCirc := c63_native_circle_test_budget stop circle he hB hCircle hRadius
    hTip hRe hCircleSmall
  obtain ⟨hSU,hPU⟩ := c104_upper_native_short_and_parallel_closed_gap
    stop S z ut up U CU he hB hulo huhi (hRadius true) hu hρadm hSmall hChartR
    hUZ hUC (hCollarStop true) hUT hUP hUPlo hUPhi hVert hScale
  obtain ⟨hSL,hPL⟩ := c105_lower_native_short_and_parallel_closed_gap
    stop S z lt lp circle D CD he hllo hlhi (hRadius false) hd hDZ hDC
    (hCollarStop false) hSmall hDepth hLTcut hLPcut hLT hLP ⟨hb,hw,hRoom⟩
  exact c103_upper_native_all_support_gap stop w circle he hB χ g hCirc ha hOut
    hRe hIm hε hLower hUpper hOrder hCentral hSplice
    (fun j t ht => hSU j _ (subset_closure ⟨t,ht,rfl⟩))
    (fun j t ht => hPU j _ (subset_closure ⟨t,ht,rfl⟩))
    (fun j t ht => hSL j _ (subset_closure ⟨t,ht,rfl⟩))
    (fun j t ht => hPL j _ (subset_closure ⟨t,ht,rfl⟩)) hSmallL

end
end Nuttall.DeficitII
