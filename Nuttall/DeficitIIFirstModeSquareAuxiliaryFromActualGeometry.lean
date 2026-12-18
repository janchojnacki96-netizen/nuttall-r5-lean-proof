import Nuttall.DeficitIIFirstModeSquareAuxiliaryOrdinaryCallbacks
import Nuttall.DeficitIIFirstModeSquareAuxiliarySameCalendarContacts
import Nuttall.DeficitID10ActualNativeMiddleLocalGeometry

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open RightStripBoundary LensEndpointActualLift

open scoped Topology Matrix Interval ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- All nine artificial edge families on ONE
    actual regular sorted height band.

    No native bank, completed face or global
    Cauchy representation is assumed.

    All common artificial banks are conclusions
    of the previously verified physical producers. -/
theorem firstMode_actual_geometry_square_auxiliary_ordinary
    {Q : Scales} {dl dh X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dl dh X (ε^8) R₀ speed count par circle)
    (hDepth : Q.V*Q.S ≤ par 1) (hρmax : ε^8 ∈ Ioc 0 Q.ρmax)
    {q p : ℕ} {u h R lam d Xr L η B K r μ : ℝ} {χ₂ : ℝ → ℝ} {W : Set ℂ} :
    let G := J.contour
    let a := par 0
    let b := par 1
    let χ := supportCut par X
    ∀ {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (C : ∀ tip,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
    (hInv : ∀ z∈ball (0:ℂ) G.Q.S,
      (D false).Z (conj z)=conj ((D true).Z z))
    (hZ : ∀ tip, (G.E tip).chart.Z=(D tip).Z)
    (hChartId : ∀ tip z,
      G.F tip z=Lc tip (z-(G.E tip).chart.tip))
    (hTip : ∀ tip,
      (G.E tip).chart.tip=
        cartPoint a (if tip then b else -b))
    (hRad : ∀ tip, (G.E tip).ρ=ε^8)
    (hOut : ∀ tip,
      (G.E tip).o=if tip then I else -I)
    (hAxisCut : ∀ tip s, s∈Icc 0 G.Q.S →
      (D tip).Z (-(s:ℂ))∈curvedCut b χ)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ,
      curvedCut b χ ∩
        {z : ℂ | ‖z-cartPoint a
          (if tip then b else -b)‖=ε^8}={v})
    (c : Fin p → ℂ) (k : Fin 2)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u)
    (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hχD : ∀ s∈Ioo (-b) b,
      HasDerivAt χ (deriv χ s) s)
    (hχC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ s∈Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ s) s)
    (hEven : ∀ s∈Icc (-b) b, χ (-s)=χ s)
    (hρb : ε^8<b)
    (hTube : ε^8≤r)
    (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤G.Q.C₁)
    (hClip : ∀ tip,
      G.Q.C₁*(G.E tip).ρ≤G.Q.S)
    (hGap : ∀ tip,
      2*(G.E tip).ρ≤
        ‖(G.E tip).chart.tip-
          (G.E (!tip)).chart.tip‖)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hμ : 0<μ)
    (hAxis :
      μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V)
    (hWidth : 2*G.Q.c₁≤G.Q.C₁)
    (hSeam :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hBranch :
      ∀ l∈closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l))=
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ z : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun z => Fin (rows (bandOf i) z).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (marks : Set ℝ)
    (hAvoid : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) marks)
    (hEndY : -b ∈ marks ∧ b ∈ marks)
    (hSeamY : ∀ tip, d8ActualStoppedLensSeam G.E G.Q tip ∈ marks)
    (hRay : ∀ tip, ((G.E tip).outRay 0).im ∈ marks)
    (hContact : ∀ i j : D8AugmentedHeightParent G.E G.N G.R, i ≠ j →
      ∀ z ∈ d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ i ∩
        d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j, z.im ∈ marks)
    (hχCont : ∀ y ∈ Ioo (-b) b, ContinuousAt χ y),
    let ell := upperVerticalGConstant a u h R lam ε
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp k
    ∀ i e j, P.label i e = Sum.inr j → ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) := by
  intro G a b χ Lc F₁ F₂ dlo dhi D C hInv hZ hChartId hTip hRad hOut hAxisCut hSingle c k HS
    hq hu hh hd ha hb₂ hDegree hR hI hχD hχC hχ₂ hEven hρb hTube hdhi hC₁ hClip hGap
    hρR hρS hSmall hμ hAxis hAngle hWidth hSeam hBranch n Y T P bands bandOf hBand rows ord
    hLabels hCoords marks hAvoid hEndY hSeamY hRay hContact hχCont
  obtain ⟨hCircleY,hSphere,hK,hV⟩ :=
    firstMode_square_auxiliary_contacts_from_same_calendar G.E G.N G.R D G.Q.C₁ b χ marks hContact
  have hLast (tip : Bool) : ((G.E tip).chart.tip+(G.E tip).o*((ε^8:ℝ):ℂ)).im∈marks := by
    have H := hRay tip
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay at H
    simpa only [zero_add,add_zero,hRad tip] using H
  exact firstMode_actual_square_auxiliary_ordinary_callbacks G D C hInv hZ hChartId hTip hRad hOut
    hAxisCut hSingle c k HS hq hu hh hd ha hb₂ hDegree hR hI hχD hχC hχ₂ hEven hρb hTube
    hdhi hC₁ hClip hGap hρR hρS hSmall hμ hAxis hAngle hWidth hSeam hBranch
    Y T P bands bandOf hBand rows ord hLabels hCoords marks hAvoid hEndY hSeamY hLast hCircleY
    (by
      intro i y hy hMiddle
      obtain ⟨h₁,h₂,_,h₃,h₄⟩ := J.middle_local_continuity_and_strict_order
        hρmax hDepth hχCont y hMiddle
      exact ⟨h₁,h₂,h₃,h₄⟩) hSphere hK hV

end
end Nuttall.DeficitII
