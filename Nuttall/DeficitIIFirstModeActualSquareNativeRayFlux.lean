import Nuttall.DeficitIIFirstModeActualSquareNativeRayOrdinary
import Nuttall.DeficitIIFirstModeNativeRayFlux
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP
import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitICauchyActualStoppedHExteriorRays
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary banks and signed flux on the same square ray edge.
The resulting integral uses the native affine height inverse. -/
theorem firstMode_actual_square_native_ray_flux
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ e,
      PhysicalEndpointInverseCertificate
        (G.E e).chart.tip (Lc e)
        G.Q.R G.Q.S (dlo e) (dhi e) G.Q.K)
    (C : ∀ e,
      Chart G.Q (G.E e).chart.tip
        (G.F e) (F₁ e) (F₂ e)
        (D e).Z (D e).Z₁ (sideSign e))
    (hZ : ∀ e, (G.E e).chart.Z=(D e).Z)
    (hTip : ∀ e,
      (G.E e).chart.tip=
        cartPoint a (if e then b else -b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOut : ∀ e, (G.E e).o=if e then I else -I)
    (hρ : ε^8∈Ioc 0 G.Q.ρmax)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hPad :
      G.Q.V*(G.Q.c₁*ε^8)≤d8AxisFixedWidth G.Q)
    (hWidth : G.Q.c₁*ε^8≤(G.Q.t₁-G.Q.t₀)/2)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent :
      src.1=Sum.inl (tip,Sum.inr none))
    (circle : Bool → ℝ) (hCircle : ∀ t, circle t=1 ∨ circle t= -1) (k : Fin 2)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl src)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (hRay : ((G.E tip).outRay 0).im ∈ marks)
    {α β : ℝ} (hα : Y band.castSucc<α) (hαβ : α<β) (hβ : β<Y band.succ)
    (hDeriv : ∀ e y, y∈Ioo (Y band.castSucc) (Y band.succ) →
      HasDerivAt (P.X band e) (P.X₁ band e y) y)
    (hOrd : ∀ y∈Ioo (Y band.castSucc) (Y band.succ), StrictMono (fun e => P.X band e y))
    (hX₁ : ContinuousOn (P.X₁ band edge.castSucc.succ) (Icc α β))
    (pole : ℂ)
    (hMiss : ∀ y∈Icc α β, cartPoint (P.X band edge.castSucc.succ y) y ≠ pole) :
    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) src

    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) src.1

    let mid := edge.castSucc.succ
    let W₀ := fun y => cartPoint (P.X band mid y) y

    let inv := fun y =>
      if tip then y-b-ε^8 else -b-ε^8-y

    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)

    let ell := upperVerticalGConstant a u h R lam ε

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let F := fun (f : Fin (P.m band+1)) z =>
      WithLp.toLp 2 (fun j : Fin 2 =>
        extendFrom
          (physicalHorizontalStripFace (P.X band) α β f)
          (fun w => H w j) z)

    let Δ := fun s =>
      firstModeVerticalDelta
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ (ε^8+s)

    cauchyArcCauchyScale 1 *
      (graphUpward
        (fun z => (F edge.castSucc z).ofLp k/(z-pole))
        α β (P.X band mid) (P.X₁ band mid) -
       graphUpward
        (fun z => (F edge.succ z).ofLp k/(z-pole))
        α β (P.X band edge.succ.castSucc)
          (P.X₁ band edge.succ.castSucc)) =

    ∫ s in s₀..s₁,
      cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) *
        (d8RowMul (F edge.succ (A.point s))
          (Δ s)).ofLp k := by
  intro A orient mid W₀ inv s₀ s₁ ell H F Δ
  have hGap : Disjoint (Ioo (Y band.castSucc) (Y band.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hl := hSort.lt_iff_lt.mp ht.1
    have hr := hSort.lt_iff_lt.mp ht.2
    change band.val < j.val at hl
    change j.val < band.val+1 at hr
    omega
  have hAttach : ((G.E tip).outRay 0).im ∈ Set.range Y := by
    rw [hCalendar]
    exact Or.inr hRay
  have hRows := actual_stopped_square_label_point_on_own_carrier G.E G.N G.R D
    G.Q.C₁ b χ Y T P bands bandOf hBand rows ord hLabels hCoords
  have hRow (y : ℝ) (hy : y∈Ioo (Y band.castSucc) (Y band.succ)) :
      W₀ y∈A.closedSource := by
    have hh := hRows band edge y hy
    rwa [hLabel] at hh
  apply firstMode_native_ray_band_flux G χ c k tip src hParent
    (hTip tip) (hRad tip) (hOut tip) circle hCircle (P.X band) (P.X₁ band) (P.label band)
    edge hLabel hα hαβ hβ hDeriv hOrd (Set.range Y) hGap hAttach
    ⟨band.castSucc,rfl⟩ ⟨band.succ,rfl⟩ pole hRow hX₁ hMiss
  intro y hy
  have hy' : y∈Ioo (Y band.castSucc) (Y band.succ) :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  obtain ⟨_,_,_,_,Hp,Hm,hJump,hBank⟩ :=
    firstMode_actual_square_native_ray_ordinary G D C hZ hTip hRad hOut
      hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip src hParent circle
      Y T P bands bandOf hBand rows ord hLabels hCoords band edge hLabel hSort marks hCalendar hRay y hy'
  exact ⟨Hp,Hm,tendsto_pi_nhds.mpr (fun k => (hBank k).1),
    tendsto_pi_nhds.mpr (fun k => (hBank k).2),hJump⟩

end
end Nuttall.DeficitII
