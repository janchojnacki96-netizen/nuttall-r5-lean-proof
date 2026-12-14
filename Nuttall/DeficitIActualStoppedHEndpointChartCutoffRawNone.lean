import Nuttall.DeficitICauchyActualStoppedHChartBuffer

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensPhysicalOrientation
open scoped Topology

/-- The strict endpoint's artificial chart cutoff has an eventual raw-none selector, independently of the row and its weight. -/
theorem d8ActualStoppedOuterLensLabel_eventually_none_at_endpoint_chart_cutoff
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (χ : ℝ → ℝ)
    {w : ℂ}
    (hFront : Q.R≤‖w-(E tip).chart.tip‖ ∨ Q.S≤‖F tip w‖)
    (hAt : if tip then d8ActualStoppedLensSeam E Q true<w.im
      else w.im<d8ActualStoppedLensSeam E Q false)
    : ∀ᶠ z : ℂ in 𝓝 w, d8ActualStoppedOuterLensLabel E Q ρ F χ z = none := by
  have hY : ∀ᶠ z : ℂ in 𝓝 w, if tip then
      d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact (Complex.continuous_im.tendsto w).eventually (Iio_mem_nhds hAt)
    · exact (Complex.continuous_im.tendsto w).eventually (Ioi_mem_nhds hAt)
  have hNorm (i : Bool) : Continuous fun z : ℂ => ‖z-(E i).chart.tip‖ :=
    (continuous_id.sub continuous_const).norm
  have hShell : ∀ᶠ z in 𝓝 w,
      (if tip then d8ActualStoppedLensSeam E Q true<z.im
        else z.im<d8ActualStoppedLensSeam E Q false) →
      (d8ActualStoppedEndpointChartRegion E Q F tip z →
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)=none) := by
    by_cases hPhys : ‖w-(E tip).chart.tip‖<Q.R
    · have hM : Q.S≤‖F tip w‖ := hFront.resolve_left (not_le_of_gt hPhys)
      have hPP : w∈closedBall (E tip).chart.tip Q.R := mem_closedBall.mpr
        (by simpa only [dist_eq_norm] using hPhys.le)
      have hCont := (C.forward w hPP).1.continuousAt
      have ht₁ : Q.t₁ < ‖F tip w‖ := Q.t₁_lt_S.trans_le hM
      have hMod' : ∀ᶠ z in 𝓝 w, Q.t₁<‖F tip z‖ :=
        hCont.norm.tendsto.eventually (Ioi_mem_nhds ht₁)
      filter_upwards [hMod'] with z hz
      intro hy hZ
      by_contra hAct
      exact (not_lt_of_ge hz.le)
        (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer E Q F F₁ F₂ Z₁ tip C
          hρ hSmall hPad hWidth hy hZ hAct).1
    · have hReach : Q.V*Q.t₁ < ‖w-(E tip).chart.tip‖ :=
        Q.physical_clearance.trans_le (le_of_not_gt hPhys)
      have hPhys' : ∀ᶠ z in 𝓝 w, Q.V*Q.t₁<‖z-(E tip).chart.tip‖ :=
        (hNorm tip).continuousAt.tendsto.eventually (Ioi_mem_nhds hReach)
      filter_upwards [hPhys'] with z hz
      intro hy hZ
      by_contra hAct
      exact (not_le_of_gt hz)
        (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer E Q F F₁ F₂ Z₁ tip C
          hρ hSmall hPad hWidth hy hZ hAct).2
  filter_upwards [hY,hShell] with z hy hReg
  by_cases hZ : d8ActualStoppedEndpointChartRegion E Q F tip z
  · rw [d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hy hZ,hReg hy hZ]
  · cases tip
    · have hY' : z.im<d8ActualStoppedLensSeam E Q false := hy
      simp only [d8ActualStoppedOuterLensLabel,if_pos hY',if_neg hZ]
    · have hY' : d8ActualStoppedLensSeam E Q true<z.im := hy
      have hL : ¬ z.im<d8ActualStoppedLensSeam E Q false :=
        not_lt_of_ge (hOrder.trans hY'.le)
      simp only [d8ActualStoppedOuterLensLabel,if_neg hL,if_pos hY',if_neg hZ]

/-- Outside an endpoint chart, including either artificial cutoff
boundary, the literal stopped H has its raw-none representative on
an entire neighborhood. This is a consequence of the checked interior
buffer for *active* labels, not continuity of a chart selector across
an arbitrary set or analyticity on a genuine jump contour. -/
theorem actual_stopped_H_eventually_raw_none_at_endpoint_chart_cutoff
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (n p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (coef : Fin p → ℂ) (ell : ℂ)
    {w : ℂ}
    (hFront : Q.R≤‖w-(E tip).chart.tip‖ ∨ Q.S≤‖F tip w‖)
    (hAt : if tip then d8ActualStoppedLensSeam E Q true<w.im
      else w.im<d8ActualStoppedLensSeam E Q false)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖) :
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ coef ell =ᶠ[𝓝 w]
      d8ActualMellinLipRawRow n p a b u h R lam d ε χ coef ell none := by
  have hLabel := d8ActualStoppedOuterLensLabel_eventually_none_at_endpoint_chart_cutoff
    E Q F F₁ F₂ Z₁ tip C hρ hSmall hPad hWidth hOrder χ hFront hAt
  have hD (i : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E i).ρ < ‖z-(E i).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk i))
  filter_upwards [hLabel,hD false,hD true] with z hz h0 h1
  have hd (i : Bool) : (E i).ρ ≤ ‖z-(E i).chart.tip‖ := by
    cases i
    · exact h0.le
    · exact h1.le
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ coef ell hd,hz]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_raw_none_at_endpoint_chart_cutoff
