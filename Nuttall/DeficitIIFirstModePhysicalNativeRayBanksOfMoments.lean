import Nuttall.DeficitIIFirstModeRaySequenceReceiptOfMoments
import Nuttall.DeficitIIFirstModeRaySequenceBankPairOfCanonical
namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.HomogeneousRow

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

/-- The literal vanishing moments provide the native bank pair on each
actual ray child, with the measurable jump of the common contour family. -/
theorem firstMode_physical_native_ray_bank_pair_of_moments
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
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
    (hq : 0 < q) (hp : 0 < p) (hdLarge : 144 ≤ d) (he : 0 < ε)
    (heM : ε*(|a|+1) ≤ 2) (hL : 0 ≤ L)
    (DGraph : SzegoData a b Xr L 1 χ (deriv χ) (fun z : ℂ => z) univ)
    (hCutSlit : curvedCut b χ ⊆ Complex.slitPlane)
    (hCutBound : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax)
    (hMom : ∀ j < p,
      let γ := physicalMomentPoint a b χ
      let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (firstModeWeight q d ε)
      Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0)
    (tip : Bool)
    (circle : Bool → ℝ)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8) :
    let μ := fun src => (volume : Measure ℝ).restrict
      (d10StoppedSource G.E G.N G.R src).support
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c (upperVerticalGConstant a u h R lam ε)
    ∀ src : D8StoppedArcIndex G.E G.N G.R, src.1 = Sum.inl (tip,Sum.inr none) →
      AEStronglyMeasurable (Δ src) (μ src) ∧ ∃ Hp Hm : ℝ → D8Row,
        FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
          κ H src (Δ src) Hp Hm := by
  intro μ Δ H src hParent
  let j := c61RayIndex G tip
  let V := fun s => firstModeVerticalDelta (q:ℝ) a b u h R lam d ε (sideSign tip) χ (ε^8+s)
  have heq (j : D8StoppedArcIndex G.E G.N G.R) (hj : j.1 = Sum.inl (tip,Sum.inr none)) :
      Δ j = V := by
    funext s
    exact firstMode_physical_native_jump_family_ray G q a b u h R lam d ε χ circle tip j hj s
  have hA : d10StoppedSource G.E G.N G.R src = (G.E tip).analyticSource (Sum.inr none) := by
    rcases src with ⟨parent,child⟩
    change parent = Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hμ : μ j = μ src := by
    change (volume : Measure ℝ).restrict (d10StoppedSource G.E G.N G.R j).support =
      (volume : Measure ℝ).restrict (d10StoppedSource G.E G.N G.R src).support
    rw [hA]
    rfl
  obtain ⟨hMeas,Hp,Hm,hLpP,hLpM,hTrace⟩ :=
    firstMode_native_ray_full_source_sequence_receipt_of_moments
      (q:=q) (h:=h) (R:=R) (lam:=lam)
      G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂
      hDegree hR hq hp hdLarge he heM hL DGraph hCutSlit hCutBound hMom tip circle κ hκ hAxis HK hMid
  have hCanon : FirstModeNativeSequenceBankPair G circle (fun _ => d8StoppedLipParent_direction)
      κ H j (Δ j) Hp Hm := by
    rw [heq j rfl]
    exact ⟨hLpP,hLpM,hTrace⟩
  have hMeas' : AEStronglyMeasurable V (μ j) := hMeas
  refine ⟨?_,Hp,Hm,firstMode_native_ray_bank_pair_of_canonical G q a b u h R lam d ε
    χ circle κ tip src hParent Hp Hm H hCanon⟩
  rw [heq src hParent,←hμ]
  exact hMeas'

end
end Nuttall.DeficitII
