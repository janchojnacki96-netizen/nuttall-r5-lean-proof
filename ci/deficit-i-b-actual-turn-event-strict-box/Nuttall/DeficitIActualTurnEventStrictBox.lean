import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitILensTransitionArgAnchor
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

namespace Nuttall.DeficitI
open Complex Filter Set Metric LensCommonCollar LensEndpointAngles
open scoped Topology
noncomputable section

/-- At an interior native physical turning parameter, the actual
forward chart and the ordinary endpoint selector admit one true local
horizontal box. The annular and slit constraints are derived from the
model turn, rather than supplied as repeated per-slice guards. -/
theorem actual_turn_common_event_strict_box
    {Q : Scales} {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (tip side : Bool)
    (DC : Chart Q A (fun z => L (z-A)) L₁ L₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hCap : 2*(Q.C₁*ρ)<Q.S)
    {r : ℝ} (hr : r∈Ioo (Q.C₁*ρ) (2*(Q.C₁*ρ)))
    (E : Bool→CauchyLensEndpointAssemblyData)
    (hTip : (E tip).chart.tip=A)
    (F : Bool→ℂ→ℂ)
    (hF : F tip = fun z => L (z-A))
    {w : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hEnvelope : ∀ z∈O,
      z≠w ∧ (∀ t : Bool, (E t).ρ < ‖z-(E t).chart.tip‖) ∧
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
              else z.im < d8ActualStoppedLensSeam E Q false)) :
    let p := lensTransition ρ Q.c₁ Q.C₁ side r
    let z₀ := D.Z p
    z₀ ∈ O →
      ∃ e>0, ∀ z∈closedBall z₀ e,
        z∈O ∧ d8ActualStoppedEndpointChartRegion E Q F tip z ∧
        F tip z∈Complex.slitPlane ∧ ‖F tip z‖∈Ioo (Q.C₁*ρ) (2*(Q.C₁*ρ)) ∧
        z≠w ∧ (∀ t : Bool, (E t).ρ < ‖z-(E t).chart.tip‖) ∧
        (if tip then d8ActualStoppedLensSeam E Q true < z.im
                else z.im < d8ActualStoppedLensSeam E Q false) := by
  intro p z₀ hzO
  have hC : 0<Q.C₁ := Q.c₁_pos.trans_le (by linarith only [hSmall,Q.c₁_pos])
  have hr0 : 0<r := (mul_pos hC hρ).trans hr.1
  have hB : LensTransitionRange ρ Q.c₁ Q.C₁ r :=
    ⟨hρ,Q.c₁_pos,hC,hSmall,hr.1.le,hr.2.le⟩
  have hpn : ‖p‖=r := lensPoint_norm r side _ hr0.le
  have hpM : p∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,hpn]
    exact (hr.2.trans hCap).le
  have hz := D.right p hpM
  have hpS : p∈Complex.slitPlane := by
    cases side
    · exact (actual_lensTransition_arg_anchor hB false false).1
    · exact (actual_lensTransition_arg_anchor hB true false).1
  have hF₀ : F tip z₀=p := by
    rw [hF]
    exact hz.2
  have hFc : ContinuousAt (F tip) z₀ := by
    rw [hF]
    exact (DC.forward z₀ (ball_subset_closedBall hz.1)).1.continuousAt
  have hPhys : ∀ᶠ z in 𝓝 z₀, ‖z-(E tip).chart.tip‖<Q.R := by
    rw [hTip]
    have h : ∀ᶠ z : ℂ in 𝓝 z₀, z∈ball A Q.R := isOpen_ball.mem_nhds hz.1
    exact h.mono (fun z hz' => by simpa only [mem_ball,dist_eq_norm] using hz')
  have hNorm : ∀ᶠ z in 𝓝 z₀, ‖F tip z‖∈Ioo (Q.C₁*ρ) (2*(Q.C₁*ρ)) := by
    apply hFc.norm.tendsto.eventually
    rw [hF₀,hpn]
    exact isOpen_Ioo.mem_nhds hr
  have hSlit : ∀ᶠ z in 𝓝 z₀, F tip z∈Complex.slitPlane :=
    hFc.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (hF₀.symm ▸ hpS))
  have hAll : ∀ᶠ z in 𝓝 z₀, z∈O ∧ d8ActualStoppedEndpointChartRegion E Q F tip z ∧
      F tip z∈Complex.slitPlane ∧ ‖F tip z‖∈Ioo (Q.C₁*ρ) (2*(Q.C₁*ρ)) := by
    filter_upwards [hO.mem_nhds hzO,hPhys,hNorm,hSlit] with z hz hzP hzN hzS
    exact ⟨hz,⟨hzP,hzN.2.trans hCap⟩,hzS,hzN⟩
  obtain ⟨e,he,hE⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  refine ⟨e/2,half_pos he,?_⟩
  intro z hzB
  obtain ⟨hO',hC',hS',hN'⟩ :=
    hE z (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hzB).trans_lt (half_lt_self he)))
  exact ⟨hO',hC',hS',hN',hEnvelope z hO'⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_common_event_strict_box
