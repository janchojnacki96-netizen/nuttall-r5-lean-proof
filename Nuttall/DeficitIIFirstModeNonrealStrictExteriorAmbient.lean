import Nuttall.DeficitIIFirstModeExteriorKAllBanks
import Nuttall.DeficitIIFirstModeOutsideDisksAmbient

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow PhysicalCutClearance
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Nonreal strict exterior ambient bound for the literal stopped row,
including the two old-K splices and the two physical rays. -/
theorem firstMode_stopped_H_nonreal_strict_exterior_ambient
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ} {U W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate
      (stop.E tip).chart.tip (Lc tip) stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (LensHorizontalOverlap.sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hTip : ∀ tip, (stop.E tip).chart.tip.im = LensHorizontalOverlap.sideSign tip*b)
    (hAxis : ∀ tip r, r ∈ Icc 0 stop.Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ)
    (c : Fin p → ℂ) (hu : 0 < u) (hh : 0 < h) (hd : 0 < d)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hR : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hDX : ∀ s ∈ Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ s) s)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ : ε^8 ∈ Ioc 0 stop.Q.ρmax) (hWidth : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ε^8)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ε^8)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ε^8))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true)
    {w : ℂ} (hIm : w.im ≠ 0) (j : Fin 2) {M : ℝ}
    (hCenters : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ = ε^8)
    (hOut : ∀ t : Bool, (stop.E t).o = if t then I else -I)
    (hPad : stop.Q.V*(stop.Q.c₁*ε^8) ≤ d8AxisFixedWidth stop.Q)
    (hLen : stop.Q.c₁*ε^8 ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d))
    (hDisk : ∀ t : Bool, (stop.E t).ρ < ‖w-(stop.E t).chart.tip‖) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ε^8) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
      g false y < χ y ∧ χ y < g true y) →
    ∃ B₀ ≥ 0, ∀ᶠ z in 𝓝 w, z ∉ range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖ ≤ B₀ := by
  intro ell H yL yU g hMid hMidCont
  have C' (t : Bool) : Chart stop.Q (stop.E t).chart.tip (stop.F t) (F₁ t) (F₂ t)
      (stop.E t).chart.Z ((D t).Z₁) (sideSign t) := by
    rw [hZ t]
    exact C t
  have hAxis' (t : Bool) (x : ℝ) (hx : x ∈ Icc 0 stop.Q.S) :
      (stop.E t).chart.Z (-(x:ℂ)) ∈ curvedCut b χ := by
    rw [hZ t]
    exact hAxis t x hx
  apply firstMode_stopped_H_ambient_outside_both_disks stop F₁ F₂ (fun t => (D t).Z₁) c C'
    hCenters hRadius hOut hρ hWidth hPad hLen hSeam.le hu hd hM hAxis' hDisk HS hTube hIm ell j hMid hI
  intro y hy hw
  have hDisk' : ∀ t : Bool, (stop.E t).ρ < ‖cartPoint (χ y) y-(stop.E t).chart.tip‖ := by
    rw [← hw]
    exact hDisk
  exact firstMode_stopped_exterior_K_all_banks (V:=firstModeLogDomain d) stop D C hZ hTip hAxis c hu hh hd ha hb₂
    hDegree hR HS hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral hSeam hy hDisk' (hMidCont y)

end
end Nuttall.DeficitII
