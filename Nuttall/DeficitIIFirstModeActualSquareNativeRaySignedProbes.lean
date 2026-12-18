import Nuttall.DeficitIIFirstModeActualSquareNativeRayOrdinary
import Nuttall.DeficitIIFirstModeNativeRayBanks
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP
import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Nuttall.DeficitICauchyActualStoppedHExteriorRays
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux

import Nuttall.DeficitIIFirstModeVerticalProbeFromOrdinaryGraph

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
/-- Exact signed probes on the outgoing ray of the same physical square band. -/
theorem firstMode_actual_square_native_ray_signed_probes
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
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

      0<s ∧ s∈A.support ∧ A.point s=w ∧ orient≠0 ∧
      ∃ Hp Hm : D8Row,
        Hp=d8RowMul Hm (1+Δ) ∧
        ∀ k : Fin 2,
          Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) orient (probe true v))).ofLp k)
            lProbe (𝓝 (Hp.ofLp k)) ∧
          Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-orient) (probe false v))).ofLp k)
            lProbe (𝓝 (Hm.ofLp k)) := by
  intro A orient ell H mid y hy w s Δ
  obtain ⟨hs,hSupp,hPoint,hOr,Hp,Hm,hJump,hBank⟩ :=
    firstMode_actual_square_native_ray_ordinary
      G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI
      tip src hParent circle Y T P bands bandOf hBand rows ord hLabels hCoords band edge
      hLabel hSort marks hCalendar hRay y hy
  change orient * (A.tangent s).im = 1 at hOr
  change s ∈ A.support at hSupp
  change A.point s = w at hPoint
  have hNZ : orient≠0 := by
    intro he
    rw [he,zero_mul] at hOr
    exact zero_ne_one hOr
  have hA : A=(G.E tip).analyticSource (Sum.inr none) := by
    change CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src=_
    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hTan : A.tangent s=(G.E tip).o := by
    rw [hA] at hSupp ⊢
    exact (G.E tip).analyticSource_tangent (Sum.inr none)
      ((G.E tip).analyticSource_support (Sum.inr none) ▸ hSupp)
  have hRe : (A.tangent s).re=0 := by rw [hTan,hOut]; cases tip <;> simp
  have hAt : w.re=P.X band mid w.im := by simp only [w,cartPoint_re,cartPoint_im]
  refine ⟨hs,hSupp,hPoint,hNZ,Hp,Hm,hJump,?_⟩
  intro k
  rw [hPoint]
  exact native_vertical_probes_of_ordinary_graph_banks probe hProbe (fun z => (H z).ofLp k)
    (P.X band mid) w (A.tangent s) orient hAt hRe hOr (Hp.ofLp k) (Hm.ofLp k)
    (hBank k).1 (hBank k).2

end
end Nuttall.DeficitII
