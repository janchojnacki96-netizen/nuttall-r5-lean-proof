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


/-- The signed jump belongs to any pair of banks obtained with the
same exact positive/negative ray probes. In particular it can be attached
to banks selected independently by integrability. -/
theorem firstMode_native_ray_selected_banks_have_actual_jump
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
    (circle : Bool → ℝ) (s : ℝ) (hs : 0<s)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) (Bp Bm : D8Row) :
    let j := c61RayIndex G tip
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    let Δ := firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
      1 (κ n) j s)) atTop (𝓝 Bp) →
    Tendsto (fun n => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
      (-1) (κ n) j s)) atTop (𝓝 Bm) →
    Bp=d8RowMul Bm (1+Δ) := by
  intro j ell H Δ hP hM
  obtain ⟨Hp,Hm,hJump,hBank⟩ :=
    firstMode_native_ray_literal_point_banks G D C hZ hTip hRad hOut hρ hSmall
      hPad hWidth hOrder c HS hu hh hd ha hb₂ hDegree hR hI tip circle s hs
  have hc (k : Fin 2) : Continuous (fun v : D8Row => v.ofLp k) :=
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
  have hBp : Bp=Hp := by
    apply PiLp.ext
    intro k
    exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hP) ((hBank k).1.comp hκ)
  have hBm : Bm=Hm := by
    apply PiLp.ext
    intro k
    exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hM) ((hBank k).2.comp hκ)
  rw [hBp,hBm]
  exact hJump

end
end Nuttall.DeficitII
