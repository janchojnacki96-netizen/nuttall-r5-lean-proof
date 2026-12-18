import Nuttall.DeficitIIFirstModeD9NativeRayPointBanks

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
/-- Choose one pair of full stopped-H bank functions on the entire positive
native ray. These limits are along the physical normal, and the same two
functions satisfy the literal jump at every positive arclength. -/
theorem firstMode_native_ray_has_whole_banks_on_support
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
    (circle : Bool → ℝ) :
    let j := c61RayIndex G tip
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    let Δ := fun s => firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    ∃ Bp Bm : ℝ → D8Row, ∀ s : ℝ, 0 < s →
      Bp s = d8RowMul (Bm s) (1 + Δ s) ∧
      Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        1 v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bp s)) ∧
      Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (-1) v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bm s)) := by
  classical
  intro j ell H Δ
  have hPoint := firstMode_native_ray_literal_point_banks (q:=q) (h:=h) (R:=R) (lam:=lam)
    G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip circle
  choose Bp₀ Bm₀ hBanks using hPoint
  let Bp : ℝ → D8Row := fun s => if hs : 0 < s then Bp₀ s hs else 0
  let Bm : ℝ → D8Row := fun s => if hs : 0 < s then Bm₀ s hs else 0
  refine ⟨Bp,Bm,?_⟩
  intro s hs
  obtain ⟨hj,hBank⟩ := hBanks s hs
  have hP : Bp s = Bp₀ s hs := by simp only [Bp,hs,dif_pos]
  have hM : Bm s = Bm₀ s hs := by simp only [Bm,hs,dif_pos]
  rw [hP,hM]
  refine ⟨hj,?_,?_⟩
  · have hc : Tendsto (fun v => (H (d10StoppedProbe circle
        (fun _ => d8StoppedLipParent_direction) 1 v j s)).ofLp)
        (𝓝[>] (0:ℝ)) (𝓝 ((Bp₀ s hs).ofLp)) :=
      tendsto_pi_nhds.mpr (fun k => (hBank k).1)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hc
  · have hc : Tendsto (fun v => (H (d10StoppedProbe circle
        (fun _ => d8StoppedLipParent_direction) (-1) v j s)).ofLp)
        (𝓝[>] (0:ℝ)) (𝓝 ((Bm₀ s hs).ofLp)) :=
      tendsto_pi_nhds.mpr (fun k => (hBank k).2)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hc

end
end Nuttall.DeficitII
