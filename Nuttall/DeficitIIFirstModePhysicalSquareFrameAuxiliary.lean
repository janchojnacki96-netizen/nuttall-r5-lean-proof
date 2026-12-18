import Nuttall.DeficitIIFirstModeSquareAuxiliaryFromActualGeometry
import Nuttall.DeficitIIFirstModePhysicalSquareFrame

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
theorem firstMode_actual_square_frame_auxiliary_ordinary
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
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame G D G.Q.C₁ b χ marks pole T)
    (hEndY : -b ∈ marks ∧ b ∈ marks)
    (hSeamY : ∀ tip, d8ActualStoppedLensSeam G.E G.Q tip ∈ marks)
    (hRay : ∀ tip, ((G.E tip).outRay 0).im ∈ marks)
    (hContact : ∀ i j : D8AugmentedHeightParent G.E G.N G.R, i ≠ j →
      ∀ z ∈ d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ i ∩
        d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j, z.im ∈ (marks : Set ℝ))
    (hχCont : ∀ y ∈ Ioo (-b) b, ContinuousAt χ y),
    let Y := F.Y
    let P := F.P
    let ell := upperVerticalGConstant a u h R lam ε
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp k
    ∀ i e j, P.label i e = Sum.inr j → ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) := by
  intro G a b χ Lc F₁ F₂ dlo dhi D C hInv hZ hChartId hTip hRad hOut hAxisCut hSingle c k HS
    hq hu hh hd ha hb₂ hDegree hR hI hχD hχC hχ₂ hEven hρb hTube hdhi hC₁ hClip hGap
    hρR hρS hSmall hμ hAxis hAngle hWidth hSeam hBranch marks pole T F
    hEndY hSeamY hRay hContact hχCont Y P ell H
  have hAvoid (i : Fin (marks.card+1)) :
      Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (marks : Set ℝ) :=
    Set.disjoint_left.mpr (fun z hz hm => F.regular i z hz hm)
  exact firstMode_actual_geometry_square_auxiliary_ordinary
    (q:=q) (h:=h) (R:=R) (lam:=lam) J hDepth hρmax
    D C hInv hZ hChartId hTip hRad hOut hAxisCut hSingle c k HS
    hq hu hh hd ha hb₂ hDegree hR hI hχD hχC hχ₂ hEven hρb hTube hdhi hC₁ hClip hGap
    hρR hρS hSmall hμ hAxis hAngle hWidth hSeam hBranch Y T P _ F.band F.band_eq
    F.rows F.ord F.label_eq (fun i e t => (F.coord_eq i e t).1)
    marks hAvoid hEndY hSeamY hRay hContact hχCont

end
end Nuttall.DeficitII
