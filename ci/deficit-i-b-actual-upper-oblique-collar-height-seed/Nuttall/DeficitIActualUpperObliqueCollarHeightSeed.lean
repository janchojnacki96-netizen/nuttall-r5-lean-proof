import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitIPhysicalEndpointUpperHorizontalBalance
import Nuttall.DeficitIPhysicalEndpointObliqueHLogDeriv
import Nuttall.DeficitIPhysicalEndpointInverseObliqueSecondJet

namespace Nuttall.DeficitI
open Complex Set Metric Filter PhaseGraphSlope AnalyticEndpointChart
open scoped Topology
noncomputable section

/-- The true upper collar has an analytic nonhorizontal seed, even
when its velocity at the tip happens to be exactly horizontal. The
only chart receipt concerns the exact inverse on a neighborhood of zero. -/
theorem actual_upper_oblique_collar_height_seed
    (E : CauchyLensEndpointAssemblyData) (k : Bool)
    {a b u h R ε : ℝ} {B κ : ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (hε : 0 < ε)
    (hER : 0 < E.chart.R) (δ : ℝ) (hδ : 0 < δ) (hTip : E.chart.tip=(⟨a,b⟩ : ℂ))
    (hB : B^2=(2:ℂ)*I*(b:ℂ)) (hBr : 0 < B.re)
    (hκ : Complex.exp (-κ) = -1)
    (hCube : (cauchyAiryLensDirection (E.collar k).side)^3=1)
    (hG : 0 < (B * phaseM u h R ε E.chart.tip).re)
    (hInv : let A := E.chart.tip
      let H := endpointH (2*I*(b:ℂ)) B (fun ξ => phaseM u h R ε (A+ξ))
      ∀ᶠ z in 𝓝 (0:ℂ), chartL H κ (E.chart.Z z-A)=z) :
    ∃ r : ℝ, r∈Ioo (-E.chart.R) E.chart.R ∧ |r| < δ ∧
      (E.chart.velocity (E.collar k).side r).im≠0 := by
  let C := E.chart
  let side := (E.collar k).side
  let v := cauchyAiryLensDirection side
  let Z := fun z => C.Z z-C.tip
  let G := fun ξ => phaseM u h R ε (C.tip+ξ)
  let H := endpointH (2*I*(b:ℂ)) B G
  let L := chartL H κ
  let U := Ioo (-C.R) C.R
  have h0 : (0:ℝ)∈U := ⟨by linarith only [hER],hER⟩
  have hZ0 : Z 0=0 := by simp [Z,C.anchor]
  have hBall : ball (0:ℂ) C.R ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hER
  have hDz (z : ℂ) (hz : z∈ball (0:ℂ) C.R) : HasDerivAt Z (C.W z) z :=
    (C.deriv z (ball_subset_closedBall hz)).sub_const _
  have hZa : AnalyticAt ℂ Z 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hBall] with z hz
    exact (hDz z hz).differentiableAt
  have hGV : AnalyticAt ℂ G 0 := by
    have he := EndpointMultiplier.phaseM_analytic_at_endpoint (u:=u) (h:=h)
      (R:=R) (ε:=ε) (A:=C.tip) hu hh
      (by change 0 ≤ E.chart.tip.re; simpa only [hTip] using ha)
      (by change 0 < |E.chart.tip.im|; simpa only [hTip,abs_of_pos hb] using hb)
    exact he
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
  by_cases hV : (C.velocity side 0).im≠0
  · exact ⟨0,h0,by simpa using hδ,hV⟩
  have hHor : (deriv Z 0*v).im=0 := by
    rw [hdZ0]
    have h := not_ne_iff.mp hV
    simpa only [CauchyLensEndpointChart.velocity,v,Complex.ofReal_zero,mul_zero] using h
  have hv : v ≠ 0 := by
    intro he
    have hv' : ‖v‖=1 := cauchyAiryLensDirection_unit side
    rw [he,norm_zero] at hv'
    norm_num at hv'
  have hBR : 0 < (B*G 0).re := by simpa [G] using hG
  obtain ⟨hGa,hGp⟩ := endpoint_upper_horizontal_multiplier_balance hb hB hBr hκ hCube hBR hEq hHor
  have hLog : 0 < (deriv H 0/H 0).im := by
    have he := physical_endpoint_oblique_endpointH_logDeriv_strict ha hb hu hh hR hε hB
    change 0 < (deriv (endpointH (2*I*(b:ℂ)) B
      (fun ξ => phaseM u h R ε (E.chart.tip+ξ))) 0 / H 0).im
    change (phaseM u h R ε (E.chart.tip+0)).re = -(phaseM u h R ε (E.chart.tip+0)).im at hGa
    change 0 < (phaseM u h R ε (E.chart.tip+0)).re at hGp
    rw [hTip] at hGa hGp
    have hp := he hGa hGp
    simpa only [H,G,C,hTip] using hp
  have hSecond := endpoint_inverse_oblique_second_im_ne_zero κ v hHa hHR hLog hZa hZ0 hInv hv hHor
  by_contra! hn
  let V := fun r : ℝ => (deriv Z (v*(r:ℂ))*v).im
  have hVE : V =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    have hSmall : ball (0:ℝ) δ ∈ 𝓝 0 := Metric.ball_mem_nhds _ hδ
    filter_upwards [isOpen_Ioo.mem_nhds h0,hSmall] with r hr hs
    have hm : v*(r:ℂ)∈ball (0:ℂ) C.R := by
      rw [mem_ball,dist_zero_right,norm_mul,(show ‖v‖=1 from cauchyAiryLensDirection_unit side),one_mul,
        Complex.norm_real,Real.norm_eq_abs]
      exact abs_lt.mpr hr
    change (deriv Z (v*(r:ℂ))*v).im=0
    rw [(hDz _ hm).deriv]
    exact hn r hr (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
  have hl : HasDerivAt (fun r : ℝ => v*(r:ℂ)) v 0 := by
    have he : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := by
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [mul_one] using he.const_mul v
  have hp : HasDerivAt (fun r : ℝ => deriv Z (v*(r:ℂ))*v)
      (deriv (deriv Z) 0*v^2) 0 := by
    have hd : HasDerivAt (deriv Z) (deriv (deriv Z) 0) (v*((0:ℝ):ℂ)) := by
      simpa only [Complex.ofReal_zero,mul_zero] using hZa.deriv.differentiableAt.hasDerivAt
    have he := hd.scomp (0:ℝ) hl
    have ht : v • deriv (deriv Z) 0 = deriv (deriv Z) 0*v := by rw [smul_eq_mul,mul_comm]
    rw [ht] at he
    have hm := he.mul_const v
    change HasDerivAt (fun r : ℝ => deriv Z (v*(r:ℂ))*v) ((deriv (deriv Z) 0*v)*v) 0 at hm
    rwa [show (deriv (deriv Z) 0*v)*v=deriv (deriv Z) 0*v^2 by ring] at hm
  have hVd : HasDerivAt V (deriv (deriv Z) 0*v^2).im 0 := by
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  exact hSecond (hVd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hVE))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_oblique_collar_height_seed
