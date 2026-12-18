import Nuttall.DeficitIIFirstModePhysicalSquareFrameEndpointOrdinary
import Nuttall.DeficitIIFirstModeNativeEndpointGeometryInputs
import Nuttall.DeficitIIFirstModeNativeRayOfExplicitFrame

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation LensEndpointAngles
open SzegoLocalTubeBound PhysicalCutClearance LowerEndpointGraph
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6200000 in
/-- Derive the endpoint-edge callback using the original geometry
and explicitly fixed sorted frame. The marks are the same marks
used by the Cauchy exhaustion. -/
theorem firstMode_actual_square_frame_endpoint_from_geometry
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d M Xr L η B K : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (hρ : ε^8 ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi)
    (hC : 2*dhi ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ par 1) (hOpp : ε^8 < par 1)
    (hTiny : Q.V*(2*(Q.C₁*ε^8)) < Q.my*Q.t₀)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame J.contour (fun tip => (J.frame tip).D)
      Q.C₁ (par 1) (supportCut par X) marks pole T)
    (hOrder : d8ActualStoppedLensSeam J.contour.E Q false ≤ d8ActualStoppedLensSeam J.contour.E Q true)
    (hMarks : actualEndpointProfileEndpointHeights J.contour.E Q.C₁ (ε^8) Q.c₁
      (fun tip right => if tip then J.stopU right else J.stopL right) ⊆ (marks : Set ℝ))
    (h0 : (0:ℝ) ∈ marks)
    (hClosed : IsClosed (curvedCut (par 1) (supportCut par X)))
    (hContacts : ∀ j, ∀ z ∈ (d10StoppedSource J.contour.E J.contour.N J.contour.R j).closedSource,
      z ∈ curvedCut (par 1) (supportCut par X) → z.im ∈ marks)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) (M*ε^8))
      (firstModeLogDomain d) W)
    (hTube : Q.V*(2*Q.C₁) < M)
    (hb : 0 < par 1) (hEnds : supportCut par X (-(par 1))=par 0 ∧ supportCut par X (par 1)=par 0)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c)) :
    let P := F.P
    let Y := F.Y
    let H := firstModeStoppedH J.contour q p (par 0) (par 1) u h R lam d ε (ε^8)
      (supportCut par X) c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip right piece,
      j.1 = actualEndpointProfileParent tip right piece →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  let G := J.contour
  let Z := fun tip => (J.frame tip).D.Z
  let χ := supportCut par X
  have hcU : (G.E true).chart.tip.im = par 1 := congrArg Complex.im (J.frame true).center
  have hcL : (G.E false).chart.tip.im = -(par 1) := congrArg Complex.im (J.frame false).center
  have hTip (tip : Bool) : (G.E tip).chart.tip = cartPoint (par 0) (sideSign tip*(par 1)) := by
    cases tip
    · simpa only [G, sideSign, neg_one_mul, if_neg Bool.false_ne_true] using
        firstMode_actual_native_tip_eq J false
    · simpa only [G, sideSign, one_mul, if_true, if_pos (rfl : true = true)] using
        firstMode_actual_native_tip_eq J true
  have hSep (tip : Bool) : 2*(par 1) ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖ := by
    have H₀ := Complex.im_le_norm ((G.E true).chart.tip-(G.E false).chart.tip)
    rw [Complex.sub_im,hcU,hcL] at H₀
    cases tip
    · change 2*(par 1) ≤ ‖(G.E false).chart.tip-(G.E true).chart.tip‖
      rw [norm_sub_rev]
      linarith
    · exact (show 2*(par 1) ≤ ‖(G.E true).chart.tip-(G.E false).chart.tip‖ by linarith)
  have he (tip : Bool) := firstMode_actual_native_endpoint_geometry J tip
  exact firstMode_physical_square_frame_endpoint_ordinary G
    (fun tip => d10FrameDeriv par tip (G.E tip).chart.tip)
    (fun tip => d10FrameSecond par tip (G.E tip).chart.tip)
    q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
    (fun tip => (J.frame tip).D) (fun tip => (J.frame tip).C)
    (fun _ _ => rfl) hOrder marks pole T F (fun tip => (J.frame tip).Z_eq.symm)
    hρ hSmall (fun _ => hdhi) (fun tip => (he tip).2.2.2.1)
    J.Lip J.lip_eq (fun tip => (he tip).1)
    (fun tip right => if tip then J.stopU right else J.stopL right) J.stop_height_receipt
    (fun tip => (he tip).2.1) (fun tip => (he tip).2.2.1)
    (fun right => d10NativeLowerGraph Q Z (ε^8) χ right)
    (fun right => d10NativeCenterGraph (ε^8) χ right)
    (fun right => d10NativeUpperGraph Q Z (ε^8) χ right)
    (fun _ => d10NativeFixedStart Q Z false) (fun _ => d10NativeFixedEnd Q Z false)
    (fun _ => -d10NativeFixedEnd Q Z true) (fun _ => -d10NativeFixedStart Q Z true)
    (fun right => by
      have hZL : (G.E false).chart.Z = (J.frame false).D.Z :=
        (J.frame false).Z_eq
      have hZU : (G.E true).chart.Z = (J.frame true).D.Z :=
        (J.frame true).Z_eq
      rw [hZL,hZU]
      exact J.labels right)
    (fun right => d8ActualFixedWindow_middleData (ρ := ε^8)
      (J.frame true).C (J.frame false).C hcU hcL hDepth χ right)
    hMarks h0 hClosed hContacts (fun _ => hC) hTiny hSep hDepth
    (fun tip => ((he (!tip)).2.2.2.1).symm ▸ hOpp)
    HS hTube hTip hb hEnds hd hu hI

end
end Nuttall.DeficitII
