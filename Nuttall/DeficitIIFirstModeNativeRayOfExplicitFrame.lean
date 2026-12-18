import Nuttall.DeficitIIFirstModePhysicalSquareFrameRayOrdinary
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation
open SzegoLocalTubeBound LowerEndpointGraph
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem firstMode_actual_native_tip_eq
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (tip : Bool) :
    (J.contour.E tip).chart.tip = cartPoint (par 0) (if tip then par 1 else -(par 1)) := by
  change (J.frame tip).E.chart.tip = _
  rw [(J.frame tip).center]
  cases tip <;> apply Complex.ext <;>
    simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

set_option maxHeartbeats 4800000 in
/-- Derive the ray branch of ordinary limits from the same
actual contour; neither the chart nor the orientation are inputs. -/
theorem firstMode_actual_square_frame_ray_from_geometry
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d Xr L η B K : ℝ} {U W : Set ℂ}
    (c : Fin p → ℂ)
    (hρ : ε^8 ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hPad : Q.V*(Q.c₁*ε^8) ≤ d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ε^8 ≤ (Q.t₁-Q.t₀)/2)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame J.contour (fun tip => (J.frame tip).D)
      Q.C₁ (par 1) (supportCut par X) marks pole T)
    (hOrder : d8ActualStoppedLensSeam J.contour.E Q false ≤ d8ActualStoppedLensSeam J.contour.E Q true)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B K (supportCut par X) (deriv (supportCut par X))
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (ha : par 0=u-h) (hb₂ : (par 1)^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (hRay : ∀ tip, ((J.contour.E tip).outRay 0).im ∈ marks) :
    let P := F.P
    let Y := F.Y
    let ell := upperVerticalGConstant (par 0) u h R lam ε
    let H := firstModeStoppedH J.contour q p (par 0) (par 1) u h R lam d ε (ε^8) (supportCut par X) c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip,
      j.1 = Sum.inl (tip,Sum.inr none) →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) :=
  firstMode_physical_square_frame_ray_ordinary J.contour (fun tip => (J.frame tip).D)
    (fun tip => (J.frame tip).C) (fun tip => (J.frame tip).Z_eq)
    (firstMode_actual_native_tip_eq J) (fun tip => (J.frame tip).radius)
    (fun tip => (J.frame tip).orientation) hρ hSmall hPad hWidth hOrder
    c HS hu hh hd ha hb₂ hDegree hR hI circle marks pole T F hRay

end
end Nuttall.DeficitII
