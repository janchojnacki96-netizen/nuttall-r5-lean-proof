import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitIPhysicalEndpointUpperHorizontalBalance
import Nuttall.DeficitIActualAiryLensDirectionCube

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter PhaseGraphSlope AnalyticEndpointChart
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- If the upper physical multiplier is not on the horizontal-balance
line, both actual model directions have a nonhorizontal seed at zero.
Only a signed analytic germ and the actual inverse identity are needed. -/
theorem firstMode_upper_oblique_seed_zero_of_angle_gap
    (E : CauchyLensEndpointAssemblyData) (k : Bool)
    {b u h R ε : ℝ} {B κ : ℂ}
    (hb : 0 < b) (hER : 0 < E.chart.R)
    (hB : B^2=(2:ℂ)*I*(b:ℂ)) (hBr : 0 < B.re)
    (hκ : Complex.exp (-κ) = -1)
    (hG : 0 < (B * phaseM u h R ε E.chart.tip).re)
    (hAngle : (phaseM u h R ε E.chart.tip).re ≠ -(phaseM u h R ε E.chart.tip).im)
    (hAnalytic : AnalyticAt ℂ (fun ξ => phaseM u h R ε (E.chart.tip+ξ)) 0)
    (hInv : let A := E.chart.tip
      let H := endpointH (2*I*(b:ℂ)) B (fun ξ => phaseM u h R ε (A+ξ))
      ∀ᶠ z in 𝓝 (0:ℂ), chartL H κ (E.chart.Z z-A)=z) :
    (E.chart.velocity k 0).im≠0 := by
  let C := E.chart
  let side := k
  let v := cauchyAiryLensDirection side
  let Z := fun z => C.Z z-C.tip
  let G := fun ξ => phaseM u h R ε (C.tip+ξ)
  let H := endpointH (2*I*(b:ℂ)) B G
  let L := chartL H κ
  have hZ0 : Z 0=0 := by simp [Z,C.anchor]
  have hBall : ball (0:ℂ) C.R ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hER
  have hDz (z : ℂ) (hz : z∈ball (0:ℂ) C.R) : HasDerivAt Z (C.W z) z :=
    (C.deriv z (ball_subset_closedBall hz)).sub_const _
  have hZa : AnalyticAt ℂ Z 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hBall] with z hz
    exact (hDz z hz).differentiableAt
  have hGV : AnalyticAt ℂ G 0 := hAnalytic
  have hHa := endpointH_analytic (c:=2*I*(b:ℂ)) (B₀:=B) hGV
  have hHR : 0 < (H 0).re := by
    simpa [H,endpointH,rootFactor_zero,G] using hG
  have hLd := (endpoint_chart_local κ hHa hHR).2.2.1
  have hdZ0 := (hDz 0 (mem_ball_self hER)).deriv
  have hInv' : (fun z : ℂ => L (Z z)) =ᶠ[𝓝 (0:ℂ)] id := hInv
  have hEq : (chartScale H κ 0)^2 * deriv Z 0 = 1 := by
    have hLd' : HasDerivAt L ((chartScale H κ 0)^2) (Z 0) := by
      rw [hZ0]
      exact hLd
    exact (hLd'.comp 0 hZa.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq hInv')
  intro hV
  have hHor : (deriv Z 0*v).im=0 := by
    rw [hdZ0]
    simpa only [CauchyLensEndpointChart.velocity,v,Complex.ofReal_zero,mul_zero] using hV
  have hBR : 0 < (B*G 0).re := by simpa [G] using hG
  have hCube : v^3 = 1 := actual_airy_lens_direction_cube side
  obtain ⟨hGa,_⟩ := endpoint_upper_horizontal_multiplier_balance hb hB hBr hκ hCube hBR hEq hHor
  exact hAngle (by simpa [G,C] using hGa)

end
end Nuttall.DeficitII
