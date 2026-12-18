import Nuttall.DeficitIIFirstModePhysicalSquareFrameCircleOrdinary
import Nuttall.DeficitIIFirstModeActualEndpointCircleGeometry
import Nuttall.DeficitIIFirstModeNativeEndpointGeometryInputs
import Nuttall.DeficitIIFirstModeNativeRayOfExplicitFrame

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation LensEndpointAngles
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6500000 in
/-- Ordinary limits on both literal circle families of the selected
physical square. Chart, radii, axis and height guards are inherited
from the actual geometry, not selected afresh. -/
theorem firstMode_actual_square_frame_circle_from_geometry
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d M Xr L η B K : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ) (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (hρ : 0 < ε^8) (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hM : 1 < M)
    (hρR : 2*ε^8 ≤ Q.R) (hρS : Q.U*(2*ε^8) ≤ Q.S)
    (hSmall : Q.K*(2*ε^8) ≤ Q.V⁻¹/8)
    (hClip : Q.C₁*ε^8 < Q.S) (hWidth : ε^8 < d8AxisFixedWidth Q)
    (hOpp : ε^8 < par 1) (hUC : Q.U < Q.C₁)
    (hOrder : d8ActualStoppedLensSeam J.contour.E Q false ≤ d8ActualStoppedLensSeam J.contour.E Q true)
    (hEven : ∀ y∈Ioo (-(par 1)) (par 1), supportCut par X (-y)=supportCut par X y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (J.frame false).D.Z (conj z)=conj ((J.frame true).D.Z z))
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) (M*ε^8))
      (firstModeLogDomain d) W)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame J.contour (fun tip => (J.frame tip).D)
      Q.C₁ (par 1) (supportCut par X) marks pole T)
    (h0 : (0:ℝ)∈marks)
    (hExt : ∀ tip, (J.contour.E tip).chart.tip.im-(J.contour.E tip).ρ∈marks ∧
      (J.contour.E tip).chart.tip.im+(J.contour.E tip).ρ∈marks) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let χ := supportCut par X
    let P := F.P
    let Y := F.Y
    let A := d10StoppedSource G.E G.N G.R
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D Q.C₁ (par 1) χ
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ j v, v∈(A j).closedSource → v∈curvedCut (par 1) χ → v.im∈marks) →
    (∀ j (tip : Bool) (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ (G.E tip).ρ →
      v.im∈marks) →
    let ell := upperVerticalGConstant (par 0) u h R lam ε
    let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip slot,
      j.1 = Sum.inl (tip,Sum.inl slot) →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  obtain ⟨hLower,hUpper,hSep⟩ := firstMode_actual_endpoint_circle_height_guards J hOpp
  exact firstMode_physical_square_frame_circle_ordinary (h:=h) (R:=R) (lam:=lam)
    J.contour (fun t => (J.frame t).D)
    (fun t => by
      simpa only [sideSign, D10ActualNativeGeometry.contour] using (J.frame t).C)
    (fun t => (J.frame t).Z_eq) (fun _ => rfl)
    (firstMode_actual_native_tip_eq J) (fun t => (J.frame t).orientation)
    (fun t => (J.frame t).radius) hq hd hρ (fun _ => hdhi) (fun _ => hC) hM HS c hI
    hu hρR hρS hSmall hClip (fun t => (J.frame t).axisCut) hWidth hLower hUpper hOrder hSep
    hEven hInv hUC marks pole T F h0 hExt

end
end Nuttall.DeficitII
