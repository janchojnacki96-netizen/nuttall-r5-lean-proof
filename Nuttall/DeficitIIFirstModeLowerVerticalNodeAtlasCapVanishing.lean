import Nuttall.DeficitIIFirstModeLowerVerticalNodeAtlasCap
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

    The original source is excluded a.e.,
    not pointwise at the rail endpoint. -/
theorem firstMode_lower_vertical_node_atlas_cap
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε T : ℝ}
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
    (hTip : (G.E false).chart.tip=cartPoint a (-b))
    (hRad : (G.E false).ρ=ε^8)
    (hOut : (G.E false).o= -I)
    (hEvent : Y i.castSucc=((G.E false).outRay 0).im)
    (hRail : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i iv.castSucc.succ y) y∈
        actualOriginalVerticalDiskPiece G.E false)
    (hCircle : ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i ic.castSucc.succ y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          src).closedSource)
    (pole : ℂ)
    (hPole : (G.E false).outRay 0≠pole) :

    let w₀ := (G.E false).outRay 0
    let y := fun δ : ℝ => Y i.castSucc+δ
    let xL := fun δ => P.X i iv.castSucc.succ (y δ)
    let xR := fun δ => P.X i ic.castSucc.succ (y δ)

    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c
      (upperVerticalGConstant a u h R lam ε)

    -- Exact ambient-envelope output of B76.
    (∃ M : ℝ, 0≤M ∧
      ∀ᶠ z in 𝓝 w₀,
        z∉range (physicalMomentPoint a b χ) →
        ∀ k : Fin 2, ‖(H z).ofLp k‖≤M) →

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
  classical
  intro w₀ y xL xR H hEnvelope
  obtain ⟨hl, hr, hy⟩ :=
    firstMode_lower_vertical_node_atlas_endpoints G Y P hY i iv ic
      hAdjacent src arc hParent hLabelV hLabelC hTip hRad hOut hEvent hRail hCircle
  have hoff (δ : ℝ) : ∀ᵐ x : ℝ ∂volume,
      (x:ℂ)+(y δ:ℂ)*I ∉ range (physicalMomentPoint a b χ) :=
    physical_horizontal_ae_off_original_source a b (y δ) χ
  refine ⟨hl, hr, hoff, ?_⟩
  intro k
  apply firstMode_horizontal_cap_vanish_of_ae
    (fun z => (H z).ofLp k) (range (physicalMomentPoint a b χ))
    w₀ pole hPole hl hr hy hoff
  obtain ⟨M, hM, hBound⟩ := hEnvelope
  exact ⟨M, hM, hBound.mono (fun z hz hOff => hz hOff k)⟩

end
end Nuttall.DeficitII
