import Nuttall.DeficitIIFirstModeNativeRayNormalProbes
import Nuttall.DeficitIIFirstModeNativeRayClearance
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


set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the verified sorted-ray banks to the physical vertical ray
at any positive native arclength. The constant graph is constructed
locally, with its attachment level excluded. -/
theorem firstMode_native_ray_literal_point_banks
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
    (circle : Bool → ℝ) (s : ℝ) (hs : 0<s) :
    let j := c61RayIndex G tip
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    let Δ := firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    ∃ Hp Hm : D8Row, Hp=d8RowMul Hm (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 v j s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp k)) ∧
        Tendsto (fun v => (H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) v j s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp k)) := by
  intro j ell H Δ
  let A := d10StoppedSource G.E G.N G.R j
  have he : A = (G.E tip).analyticSource (.inr none) := rfl
  have hRay (t : ℝ) : (G.E tip).outRay t =
      cartPoint a (if tip then b+(ε^8+t) else -b-(ε^8+t)) := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hTip tip,hRad tip,hOut tip]
    cases tip <;> simp [cartPoint] <;> push_cast <;> ring
  let y := if tip then b+(ε^8+s) else -b-(ε^8+s)
  let lo := y-s/2
  let hi := y+s/2
  let T (v : ℝ) := if tip then v-b-ε^8 else -b-ε^8-v
  let X : Fin (1+2) → ℝ → ℝ := fun _ _ => a
  let label : Fin 1 → D8AugmentedHeightParent G.E G.N G.R := fun _ => Sum.inl j
  let Y : Set ℝ := {((G.E tip).outRay 0).im}
  have hlo : lo<y := by dsimp [lo]; linarith
  have hhi : y<hi := by dsimp [hi]; linarith
  have hTy : T y=s := by
    cases tip <;> simp [T,y] <;> ring
  have hT (v : ℝ) (hv : v∈Ioo lo hi) : 0<T v := by
    obtain ⟨hl,hr⟩ := hv
    cases tip
    · simp [lo,hi,y] at hl hr
      simp [T]
      linarith only [hr,hs]
    · simp [lo,hi,y] at hl hr
      simp [T]
      linarith only [hl,hs]
  have hAvoid : Disjoint (Ioo lo hi) Y := by
    rw [Set.disjoint_left]
    intro v hv hMem
    have hvEq : v=((G.E tip).outRay 0).im := hMem
    rw [hRay,cartPoint_im] at hvEq
    have ht := hT v hv
    rw [hvEq] at ht
    cases tip <;> simp [T] at ht
  have hRow (v : ℝ) (hv : v∈Ioo lo hi) :
      cartPoint (X (0:Fin 1).castSucc.succ v) v ∈
        d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ (label 0) := by
    change cartPoint a v ∈ A.closedSource
    have hS : T v∈(G.E tip).support (.inr none) := hT v hv
    have hPt : A.point (T v) = (G.E tip).outRay (T v) := by
      rw [he]
      exact (G.E tip).analyticSource_point (.inr none) hS
    have hSupp : T v∈A.support := by rw [he,(G.E tip).analyticSource_support]; exact hS
    apply subset_closure
    refine ⟨T v,hSupp,?_⟩
    rw [hPt,hRay]
    congr 1
    cases tip <;> simp [T] <;> ring
  have hGraph : ∀ v∈Icc y y, HasDerivAt (X (0:Fin 1).castSucc.succ) 0 v :=
    fun v _ => hasDerivAt_const v a
  have hTan : ∀ v∈Icc y y, (A.tangent (T v)).re = (0:ℝ)*(A.tangent (T v)).im := by
    intro v hv
    have hvy : v=y := le_antisymm hv.2 hv.1
    subst v
    rw [hTy,he,(G.E tip).analyticSource_tangent (.inr none)
      (show s∈(G.E tip).support (.inr none) from hs)]
    change (G.E tip).o.re = 0 * (G.E tip).o.im
    rw [hOut tip]
    cases tip <;> simp
  obtain ⟨_,_,_,_,Hp,Hm,hJump,hBank⟩ :=
    firstMode_native_ray_band_normal_probes G D C hZ hTip hRad hOut hρ hSmall hPad hWidth
      hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip j rfl circle X label 0 rfl
      (α:=y) (β:=y) hlo hhi hRow Y hAvoid (mem_singleton _) (fun _ => 0)
      hGraph hTan y ⟨le_rfl,le_rfl⟩
  have hEq : (if tip then y-b-ε^8 else -b-ε^8-y)=s := hTy
  rw [hEq] at hJump hBank
  refine ⟨Hp,Hm,hJump,fun k => ?_⟩
  have hP := (hBank k).1
  have hM := (hBank k).2
  constructor
  · simpa only [openedLipPhysicalNormal,d10StoppedProbe,d10StoppedOrientation,mul_one] using hP
  · simpa only [openedLipPhysicalNormal,d10StoppedProbe,d10StoppedOrientation,mul_neg_one] using hM

end
end Nuttall.DeficitII
