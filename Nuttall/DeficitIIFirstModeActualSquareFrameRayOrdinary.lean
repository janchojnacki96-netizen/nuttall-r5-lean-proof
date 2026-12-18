import Nuttall.DeficitIIFirstModePhysicalSquareFrameRayOrdinary
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation
open SzegoLocalTubeBound LowerEndpointGraph
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4800000 in
/-- Derive the ray branch of ordinary limits from the same
actual contour; neither the chart nor the orientation are inputs. -/
theorem firstMode_actual_square_frame_ray_ordinary
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d Xr L η B K : ℝ} {U W : Set ℂ}
    (c : Fin p → ℂ)
    (hρ : ε^8 ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hPad : Q.V*(Q.c₁*ε^8) ≤ d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ε^8 ≤ (Q.t₁-Q.t₀)/2)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let a := par 0
    let b := par 1
    let χ := supportCut par X
    ∀ (F : FirstModePhysicalSquareFrame G D Q.C₁ b χ marks pole T),
    d8ActualStoppedLensSeam G.E Q false ≤ d8ActualStoppedLensSeam G.E Q true →
    SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U
      (firstModeLogDomain d) W →
    0 < u → 0 < h → 0 < d → a=u-h → b^2=4*u*h →
    (q:ℝ)*lam=(p:ℝ) →
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (firstModeSourceDensity q p a b d ε χ c) →
    (∀ tip, ((G.E tip).outRay 0).im ∈ marks) →
    let P := F.P
    let Y := F.Y
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip,
      j.1 = Sum.inl (tip,Sum.inr none) →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro G D a b χ F hOrder HS hu hh hd ha hb₂ hDegree hR hI hRay
  have hTip (tip : Bool) : (G.E tip).chart.tip = cartPoint a (if tip then b else -b) := by
    change (J.frame tip).E.chart.tip = _
    rw [(J.frame tip).center]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  exact firstMode_physical_square_frame_ray_ordinary G D (fun tip => (J.frame tip).C)
    (fun tip => (J.frame tip).Z_eq) hTip (fun tip => (J.frame tip).radius)
    (fun tip => (J.frame tip).orientation) hρ hSmall hPad hWidth hOrder
    c HS hu hh hd ha hb₂ hDegree hR hI circle marks pole T F hRay

end
end Nuttall.DeficitII
