import Nuttall.DeficitIIFirstModeD9PhysicalRayL2FromNormalization
import Nuttall.DeficitIIFirstModeD9RayWholeBanksOnSupport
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

open scoped Topology Matrix Interval BigOperators

noncomputable section

set_option autoImplicit false


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The same two square-compatible ray traces satisfy the unrestricted
positive normal limits, are square-integrable, and jump by the literal D9
matrix. The only decay premise concerns the normalized physical row. -/
theorem firstMode_native_ray_L2_whole_banks_of_normalized_row_decay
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
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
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
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    (hNormalized :
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ᶠ z : ℂ in cocompact ℂ,
          z ∉ range (physicalMomentPoint a b χ) →
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c (upperVerticalGConstant a u h R lam ε) z).1‖
              ≤ C₀/‖z‖ ∧
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c (upperVerticalGConstant a u h R lam ε) z).2‖
              ≤ C₀/‖z‖) :
    let j := c61RayIndex G tip
    let A := firstModeNativeSource G j
    let μ := (volume : Measure ℝ).restrict A.support
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    let Δ := fun s => firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    AEStronglyMeasurable Δ μ ∧ ∃ Bp Bm : ℝ → D8Row,
      MemLp Bp 2 μ ∧ MemLp Bm 2 μ ∧
      ∀ s>0, Bp s=d8RowMul (Bm s) (1+Δ s) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          1 v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bp s)) ∧
        Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
          (-1) v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bm s)) := by
  intro j A μ ell H Δ
  obtain ⟨hΔ,Bp,Bm,hBp,hBm,hSeq⟩ :=
    firstMode_native_ray_L2_banks_of_normalized_row_decay (q:=q) (h:=h) (R:=R) (lam:=lam)
      G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂
      hDegree hR hI tip circle κ hκ hAxis HK hMid hNormalized
  obtain ⟨U₀,V₀,hWhole⟩ :=
    firstMode_native_ray_has_whole_banks_on_support (q:=q) (h:=h) (R:=R) (lam:=lam)
      G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂
      hDegree hR hI tip circle
  refine ⟨hΔ,Bp,Bm,hBp,hBm,?_⟩
  intro s hs
  obtain ⟨hJump,hSp,hSm⟩ := hSeq s hs
  obtain ⟨_,hWp,hWm⟩ := hWhole s hs
  have hp : Bp s = U₀ s := tendsto_nhds_unique hSp (hWp.comp hκ)
  have hm : Bm s = V₀ s := tendsto_nhds_unique hSm (hWm.comp hκ)
  exact ⟨hJump,hp.symm ▸ hWp,hm.symm ▸ hWm⟩

end
end Nuttall.DeficitII
