import Nuttall.DeficitIIFirstModeRayFullSourceSequenceReceipt
import Nuttall.DeficitIIFirstModeNormalizedDecay
import Nuttall.DeficitIIFirstModeD7FarField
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

/-- Literal vanishing moments supply the full physical ray L² banks.
The decay premise is derived on the same row and normalizing constant. -/
theorem firstMode_native_ray_full_source_sequence_receipt_of_moments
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
    let j := c61RayIndex G tip
    let A := firstModeNativeSource G j
    let μ := (volume : Measure ℝ).restrict A.support
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    let Δ := fun s => firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    AEStronglyMeasurable Δ μ ∧ ∃ Bp Bm : ℝ → D8Row,
      MemLp Bp 2 μ ∧ MemLp Bm 2 μ ∧
      ∀ᵐ s ∂μ, Bp s=d8RowMul (Bm s) (1+Δ s) ∧
        Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 (κ n) j s)) atTop (𝓝 (Bp s)) ∧
        Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) (κ n) j s)) atTop (𝓝 (Bm s)) := by
  have hD7 := firstMode_source_D7_farField hq hdLarge he DGraph.height_pos heM hL
    DGraph.graph_cont ⟨DGraph.left_end,DGraph.right_end⟩ DGraph.graph_deriv_bound
    hCutSlit hCutBound c hMom
  have hNorm := firstModeNormalizedRow_decay_signed (R:=R) hp hu hh hb₂ hDegree DGraph c
    (upperVerticalGConstant a u h R lam ε)
    (by simpa only [firstModeY₂,firstModeSourceDensity] using hD7.2)
  exact firstMode_native_ray_full_source_sequence_receipt G D C hZ hTip hRad hOut hρ
    hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hD7.1 tip circle κ hκ
    hAxis HK hMid hNorm

end
end Nuttall.DeficitII
