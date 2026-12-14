import Nuttall.DeficitIIFirstModeLowerVerticalNodeAtlasCapVanishing
import Nuttall.DeficitIIFirstModeLowerVerticalNodeHEnvelope
import Nuttall.DeficitIIFirstModeUpperVerticalNodeFlux
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases
import Nuttall.DeficitIActualStoppedHCircleHorizontalCap
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator Interval

open scoped Topology Interval

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual shrinking horizontal cap between
    the lower short old vertical and its
    adjacent right circle row.

    The height is the ORIGINAL atlas trim.
    No new angular parametrization is introduced.

    The ambient envelope comes from the actual bank data.
    The original source is excluded a.e.,
    not pointwise at the rail endpoint. -/
theorem firstMode_lower_vertical_node_atlas_cap_from_bank_data
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε T Xr L η B K r μ : ℝ}
    {W : Set ℂ}
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    {n : ℕ} (Y : Fin (n+2) → ℝ)
    {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates
      G.E G.N G.R Y T carrier)
    (hY : StrictMono Y)
    (i : Fin (n+1))
    (iv ic : Fin (P.m i))
    (hAdjacent : ic.val=iv.val+1)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (arc : Fin 24)
    (hParent :
      src.1=Sum.inl (false,Sum.inl arc))
    (hLabelV :
      P.label i iv=Sum.inr (some (Sum.inl false)))
    (hLabelC : P.label i ic=Sum.inl src)
    (hEvent : Y i.castSucc=((G.E false).outRay 0).im)
    (hRail : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i iv.castSucc.succ y) y∈
        actualOriginalVerticalDiskPiece G.E false)
    (hCircle : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i ic.castSucc.succ y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          src).closedSource)
    {FU₁ FU₂ FL₁ FL₂ ZU₁ ZL₁ : ℂ → ℂ}
    (CU : Chart G.Q (cartPoint a b) (G.F true) FU₁ FU₂
      (G.E true).chart.Z ZU₁ 1)
    (CL : Chart G.Q (cartPoint a (-b)) (G.F false) FL₁ FL₂
      (G.E false).chart.Z ZL₁ (-1))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hTipU : (G.E true).chart.tip=cartPoint a b)
    (hTipL : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOutU : (G.E true).o=I)
    (hOutL : (G.E false).o= -I)
    (hTube : ε^8<r)
    (hρR : 2*ε^8≤G.Q.R)
    (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hμ : 0<μ)
    (hAxis : μ*‖ZU₁ 0‖≤(-ZU₁ 0).re)
    (hAngle : G.Q.K*(2*ε^8)<μ/G.Q.V)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (pole : ℂ)
    (hPole : (G.E false).outRay 0≠pole) :

    let w₀ := (G.E false).outRay 0
    let y := fun δ : ℝ => Y i.castSucc+δ
    let xL := fun δ => P.X i iv.castSucc.succ (y δ)
    let xR := fun δ => P.X i ic.castSucc.succ (y δ)

    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c
      (upperVerticalGConstant a u h R lam ε)

    Tendsto xL (𝓝[>] (0:ℝ)) (𝓝 w₀.re) ∧
    Tendsto xR (𝓝[>] (0:ℝ)) (𝓝 w₀.re) ∧

    (∀ δ : ℝ, ∀ᵐ x : ℝ ∂volume,
      (x:ℂ)+(y δ:ℂ)*I∉
        range (physicalMomentPoint a b χ)) ∧

    (∀ k : Fin 2,
      Tendsto
        (fun δ : ℝ => graphHorizontal
          (fun z => (H z).ofLp k/(z-pole))
          (y δ) (xL δ) (xR δ))
        (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  intro w₀ y xL xR H
  have hE := firstMode_lower_vertical_node_H_envelope G (h:=h) (R:=R) (lam:=lam) c CU CL HS
    hq hu hd hTipU hTipL hRad hOutU hOutL hTube hρR hρS hμ hAxis
    hAngle hWidth hLower hUpper hOrder hSeparate hUC hClip hI
  exact firstMode_lower_vertical_node_atlas_cap G χ c Y P hY i iv ic hAdjacent
    src arc hParent hLabelV hLabelC hTipL (hRad false) hOutL hEvent hRail hCircle
    pole hPole hE

end
end Nuttall.DeficitII
