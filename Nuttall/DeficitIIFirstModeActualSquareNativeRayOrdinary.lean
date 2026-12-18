import Nuttall.DeficitIIFirstModeNativeRayBanks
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

set_option maxHeartbeats 3200000 in
/-- Exterior ray banks on the very edge chosen by the actual growing
square atlas. The attachment is inherited from its own finite calendar. -/
theorem firstMode_actual_square_native_ray_ordinary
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
    (circle : Bool → ℝ)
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
    (hRay : ((G.E tip).outRay 0).im ∈ marks) :
    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents G.E G.N G.R) src

    let orient :=
      d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction)
        src.1

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell

    let mid := edge.castSucc.succ

    ∀ y∈Ioo (Y band.castSucc) (Y band.succ),

      let w := cartPoint (P.X band mid y) y

      let s := if tip then y-b-ε^8
        else -b-ε^8-y

      let Δ := firstModeVerticalDelta
        (q:ℝ) a b u h R lam d ε
        (sideSign tip) χ (ε^8+s)

      0<s ∧

      s∈A.support ∧

      A.point s=w ∧

      orient*(A.tangent s).im=1 ∧

      ∃ Hp Hm : D8Row,

        Hp=d8RowMul Hm (1+Δ) ∧
        ∀ k : Fin 2,
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | z.re<P.X band mid z.im}] w) (𝓝 (Hp.ofLp k)) ∧
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | P.X band mid z.im<z.re}] w) (𝓝 (Hm.ofLp k)) := by
  intro A orient ell H mid y hy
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
  exact firstMode_native_ray_band_row_banks G D C hZ hTip hRad hOut
    hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip src hParent circle
    (P.X band) (P.label band) edge hLabel hy.1 hy.2 (hRows band edge)
    (Set.range Y) hGap hAttach y ⟨le_rfl,le_rfl⟩

end
end Nuttall.DeficitII
