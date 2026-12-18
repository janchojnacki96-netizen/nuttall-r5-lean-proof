import Nuttall.DeficitIIFirstModeNativeRayBanks
import Nuttall.DeficitIActualStoppedNativeSortedNormalSideFilter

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

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Signed normal probes on the two actual native outer rays, with
both coordinates reading one physical row on each bank. -/
theorem firstMode_native_ray_band_normal_probes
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
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (label : Fin n →
      D8AugmentedHeightParent G.E G.N G.R)
    (i : Fin n)
    (hLabel : label i=Sum.inl src)
    {lo hi α β : ℝ}
    (hα : lo<α) (hβ : β<hi)
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X i.castSucc.succ y) y∈
        d8AugmentedHeightParentCarrier
          G.E G.N G.R D G.Q.C₁ b χ (label i))
    (Y : Set ℝ)
    (hAvoid : Disjoint (Ioo lo hi) Y)
    (hAttachY : ((G.E tip).outRay 0).im∈Y)
    (X₁ : ℝ → ℝ)
    (hGraph : ∀ y∈Icc α β, HasDerivAt (X i.castSucc.succ) (X₁ y) y)
    (hTang : ∀ y∈Icc α β,
      let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src
      let s := if tip then y-b-ε^8 else -b-ε^8-y
      (A.tangent s).re = X₁ y * (A.tangent s).im) :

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

    let mid := i.castSucc.succ

    ∀ y∈Icc α β,

      let w := cartPoint (X mid y) y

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
          Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s)
            (A.tangent s) orient v)).ofLp k)
            (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp k)) ∧
          Tendsto (fun v => (H (openedLipPhysicalNormal (A.point s)
            (A.tangent s) (-orient) v)).ofLp k)
            (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp k)) := by
  intro A orient ell H mid y hy w s Δ
  obtain ⟨hs,hsA,hPt,hSign,Hp,Hm,hJump,hBank⟩ :=
    firstMode_native_ray_band_row_banks G D C hZ hTip hRad hOut hρ hSmall
      hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip src hParent
      circle X label i hLabel hα hβ hRow Y hAvoid hAttachY y hy
  have hPt' : A.point s = cartPoint (X mid y) y := hPt
  have hY : (A.point s).im = y := by rw [hPt',cartPoint_im]
  have hX : (A.point s).re = X mid (A.point s).im := by
    rw [hPt',cartPoint_re,cartPoint_im]
  have hD : HasDerivAt (X mid) (X₁ y) (A.point s).im := by
    rw [hY]
    exact hGraph y hy
  have hTan : (A.tangent s).re = X₁ y * (A.tangent s).im := hTang y hy
  have hOne : orient * (A.tangent s).im = 1 := hSign
  have hNeg : (-orient) * (A.tangent s).im = -1 := by rw [neg_mul,hOne]
  have hW := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s orient (X mid) (X₁ y) hX hD hTan (by rw [hOne]; norm_num)
  have hE := actual_stopped_native_sorted_normal_side_filter G.E G.N G.R src
    s (-orient) (X mid) (X₁ y) hX hD hTan (by rw [hNeg]; norm_num)
  have hW' : Tendsto (openedLipPhysicalNormal (A.point s) (A.tangent s) orient)
      (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | z.re<X mid z.im}] w) := by
    change Tendsto _ _ (𝓝[{z : ℂ | if 0<orient*(A.tangent s).im
      then z.re<X mid z.im else X mid z.im<z.re}] (A.point s)) at hW
    calc
      Filter.map _ _ ≤ (𝓝[{z : ℂ | z.re<X mid z.im}] (A.point s)) := by
        simpa only [Filter.Tendsto, hOne, zero_lt_one, if_true] using hW
      _ = (𝓝[{z : ℂ | z.re<X mid z.im}] w) :=
        congrArg (fun z : ℂ => 𝓝[{v : ℂ | v.re<X mid v.im}] z) hPt
  have hE' : Tendsto (openedLipPhysicalNormal (A.point s) (A.tangent s) (-orient))
      (𝓝[>] (0:ℝ)) (𝓝[{z : ℂ | X mid z.im<z.re}] w) := by
    change Tendsto _ _ (𝓝[{z : ℂ | if 0<(-orient)*(A.tangent s).im
      then z.re<X mid z.im else X mid z.im<z.re}] (A.point s)) at hE
    have hn : ¬ (0:ℝ)< -1 := by norm_num
    calc
      Filter.map _ _ ≤ (𝓝[{z : ℂ | X mid z.im<z.re}] (A.point s)) := by
        simpa only [Filter.Tendsto, hNeg, if_neg hn] using hE
      _ = (𝓝[{z : ℂ | X mid z.im<z.re}] w) :=
        congrArg (fun z : ℂ => 𝓝[{v : ℂ | X mid v.im<v.re}] z) hPt
  exact ⟨hs,hsA,hPt,hSign,Hp,Hm,hJump,fun k =>
    ⟨(hBank k).1.comp hW',(hBank k).2.comp hE'⟩⟩

end
end Nuttall.DeficitII
