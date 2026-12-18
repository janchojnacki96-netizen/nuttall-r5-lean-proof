import Nuttall.DeficitIIFirstModePhysicalSquareFrameEndpointOrdinary
import Nuttall.DeficitID10ActualNativeContourPhysicalReceipts
import Nuttall.DeficitICauchyActualFixedWindowBand

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap LensEndpointActualLift RightStripBoundary LensPhysicalOrientation
open SzegoLocalTubeBound PhysicalCutClearance LowerEndpointGraph
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6300000 in
/-- Endpoint ordinary limits with the inverse, collar entrance,
stops and native middle labels taken from the very same actual
contour, with no free replacement for any of these objects. -/
theorem firstMode_actual_square_frame_endpoint_ordinary
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d M Xr L η B K : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (hρ : ε^8 ∈ Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi)
    (hC : 2*dhi ≤ Q.C₁) (hDepth : Q.V*Q.S ≤ par 1) (hOpp : ε^8 < par 1)
    (hTiny : Q.V*(2*(Q.C₁*ε^8)) < Q.my*Q.t₀)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ) :
    let G := J.contour
    let D := fun tip => (J.frame tip).D
    let a := par 0
    let b := par 1
    let χ := supportCut par X
    let stop : Bool → Bool → ℝ := fun tip right => if tip then J.stopU right else J.stopL right
    ∀ (F : FirstModePhysicalSquareFrame G D Q.C₁ b χ marks pole T),
    d8ActualStoppedLensSeam G.E Q false ≤ d8ActualStoppedLensSeam G.E Q true →
    actualEndpointProfileEndpointHeights G.E Q.C₁ (ε^8) Q.c₁ stop ⊆ (marks : Set ℝ) →
    (0:ℝ) ∈ marks →
    IsClosed (curvedCut b χ) →
    (∀ j, ∀ z ∈ (d10StoppedSource G.E G.N G.R j).closedSource,
      z ∈ curvedCut b χ → z.im ∈ marks) →
    SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W →
    Q.V*(2*Q.C₁) < M →
    0 < b → (χ (-b)=a ∧ χ b=a) → 0 < d → 0 < u →
    Integrable (firstModeSourceDensity q p a b d ε χ c) →
    let P := F.P
    let Y := F.Y
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip right piece,
      j.1 = actualEndpointProfileParent tip right piece →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro G D a b χ stop F hOrder hMarks h0 hClosed hContacts HS hTube hb hEnds hd hu hI
  have hcU : (G.E true).chart.tip.im = b := congrArg Complex.im (J.frame true).center
  have hcL : (G.E false).chart.tip.im = -b := congrArg Complex.im (J.frame false).center
  have hTip (tip : Bool) : (G.E tip).chart.tip = cartPoint a (sideSign tip*b) := by
    change (J.frame tip).E.chart.tip = _
    rw [(J.frame tip).center]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,sideSign,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hSep (tip : Bool) : 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖ := by
    have H₀ := Complex.im_le_norm ((G.E true).chart.tip-(G.E false).chart.tip)
    rw [Complex.sub_im,hcU,hcL] at H₀
    cases tip
    · change 2*b ≤ ‖(G.E false).chart.tip-(G.E true).chart.tip‖
      rw [norm_sub_rev]
      linarith
    · exact (show 2*b ≤ ‖(G.E true).chart.tip-(G.E false).chart.tip‖ by linarith)
  have hAxis (tip : Bool) (t : ℝ) (ht : t∈Icc 0 Q.S) :
      (G.E tip).chart.Z (-(t:ℂ))∈curvedCut b χ := by
    change (J.frame tip).E.chart.Z (-(t:ℂ))∈_
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).axisCut t ht
  have hEntry (tip right : Bool) :
      let s := ((G.E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ Q.C₁*(ε^8) ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(G.E tip).chart.tip‖ = ε^8 := by
    have H₀ := (J.frame tip).bank right
    exact ⟨H₀.1.le,H₀.2.1.le,H₀.2.2.2.2.1⟩
  let Z := fun tip => (D tip).Z
  let gL := fun right => d10NativeLowerGraph Q Z (ε^8) χ right
  let gM := fun right => d10NativeCenterGraph (ε^8) χ right
  let gU := fun right => d10NativeUpperGraph Q Z (ε^8) χ right
  exact firstMode_physical_square_frame_endpoint_ordinary G
    (fun tip => d10FrameDeriv par tip (G.E tip).chart.tip)
    (fun tip => d10FrameSecond par tip (G.E tip).chart.tip)
    q p a b u h R lam d ε (ε^8) χ c ell D (fun tip => (J.frame tip).C)
    (fun _ _ => rfl) hOrder marks pole T F (fun tip => (J.frame tip).Z_eq.symm)
    hρ hSmall (fun _ => hdhi) (fun tip => (J.frame tip).radius)
    J.Lip J.lip_eq hAxis stop J.stop_height_receipt
    (fun t right => (J.frame t).collarStop (endpointLensUpper t right)) hEntry
    gL gM gU (fun _ => d10NativeFixedStart Q Z false) (fun _ => d10NativeFixedEnd Q Z false)
    (fun _ => -d10NativeFixedEnd Q Z true) (fun _ => -d10NativeFixedStart Q Z true)
    J.labels (fun right => d8ActualFixedWindow_middleData (ρ := ε^8)
      (J.frame true).C (J.frame false).C hcU hcL hDepth χ right)
    hMarks h0 hClosed hContacts (fun _ => hC) hTiny hSep hDepth
    (fun tip => by
      change (J.frame (!tip)).E.ρ < b
      rw [(J.frame (!tip)).radius]
      exact hOpp)
    HS hTube hTip hb hEnds hd hu hI

end
end Nuttall.DeficitII
