import Nuttall.DeficitIIFirstModeNativeCircleOfExplicitFrame
import Nuttall.DeficitIIFirstModeNativeEndpointOfExplicitFrame
import Nuttall.DeficitIIFirstModePhysicalSquareFrameMiddleOrdinary
import Nuttall.DeficitIIFirstModeSquareNativeOrdinaryParentCases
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

set_option maxHeartbeats 8800000 in
/-- Derive the ordinary two-sided limits for every native edge of the
same physical square, by the four exhaustive physical parent cases. -/
theorem firstMode_actual_square_frame_all_native_ordinary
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
      (J.contour.E tip).chart.tip.im+(J.contour.E tip).ρ∈marks)
    (hIoc : ε^8 ∈ Ioc 0 Q.ρmax) (hClips : 2*Q.c₁ ≤ Q.C₁)
    (hPad : Q.V*(Q.c₁*ε^8) ≤ d8AxisFixedWidth Q)
    (hRayWidth : Q.c₁*ε^8 ≤ (Q.t₁-Q.t₀)/2)
    (hh : 0 < h) (ha : par 0=u-h) (hb₂ : (par 1)^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hRay : ∀ tip, ((J.contour.E tip).outRay 0).im ∈ marks)
    (hDepth : Q.V*Q.S ≤ par 1) (hTiny : Q.V*(2*(Q.C₁*ε^8)) < Q.my*Q.t₀)
    (hEndpointMarks : actualEndpointProfileEndpointHeights J.contour.E Q.C₁ (ε^8) Q.c₁
      (fun tip right => if tip then J.stopU right else J.stopL right) ⊆ (marks : Set ℝ))
    (hClosed : IsClosed (curvedCut (par 1) (supportCut par X)))
    (hEndTube : Q.V*(2*Q.C₁) < M) (hb : 0 < par 1)
    (hEnds : supportCut par X (-(par 1))=par 0 ∧ supportCut par X (par 1)=par 0)
    (hMidTube : (max (Q.c₁/Q.m) 1)*(ε^8) < M*ε^8)
    (hMidRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (hSeam : ∀ tip, d8ActualStoppedLensSeam J.contour.E Q tip ∈ marks) :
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
    ∀ i e j, P.label i e = Sum.inl j →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro G D χ P Y A carrier hContact hOld hAux ell H
  exact firstMode_square_native_ordinary_of_actual_parent_cases G H P
    (firstMode_actual_square_frame_circle_from_geometry J (h:=h) (R:=R) (lam:=lam)
      c hq hd hu hρ hdhi hC hM hρR hρS hSmall hClip hWidth hOpp hUC hOrder hEven hInv
      HS hI marks pole T F h0 hExt hContact hOld hAux)
    (firstMode_actual_square_frame_ray_from_geometry J c hIoc hClips hPad hRayWidth
      marks pole T F hOrder HS hu hh hd ha hb₂ hDegree hR hI hRay)
    (firstMode_actual_square_frame_endpoint_from_geometry J c ell hIoc hClips hdhi hC hDepth hOpp
      hTiny marks pole T F hOrder hEndpointMarks h0 hClosed hOld HS hEndTube hb hEnds hd hu hI)
    (firstMode_physical_square_frame_middle_ordinary (h:=h) (R:=R) (lam:=lam)
      J hDepth hIoc c hMidTube hMidRad hCont HS hd hu hI marks pole T F hSeam)

end
end Nuttall.DeficitII
