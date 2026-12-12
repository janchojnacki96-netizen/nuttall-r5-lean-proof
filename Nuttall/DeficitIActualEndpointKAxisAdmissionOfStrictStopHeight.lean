import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyCommonAxisFixedWidth

namespace Nuttall.DeficitI
open Complex Set Filter Metric CurvedRoot TruncatedDeformation LensCommonCollar LensHorizontalOverlap
  LensPhysicalOrientation
open scoped Topology
noncomputable section

/-- Every strict endpoint-window height on the old physical cut is
reached by the genuine negative model axis, somewhere strictly
between zero and t₁ in that very chart. The result gives ordinary
axis incidence at nearby heights, not merely a coordinate at the
chosen point. -/
theorem actual_endpoint_K_axis_admission_of_strict_stop_height
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) (tip : Bool) {L : ℂ→ℂ}
    {dlo dhi b : ℝ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hZ : (E tip).chart.Z=D.Z)
    (hTip : ((E tip).chart.tip).im=sideSign tip*b)
    (hAxis : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ)) ∈ curvedCut b χ)
    {y : ℝ} (hy : y∈Ioo (-b) b)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < y
      else y < d8ActualStoppedLensSeam E Q false) :
    ∃ t∈Ioo 0 Q.S,
      cartPoint (χ y) y = D.Z (-(t:ℂ)) ∧
      cartPoint (χ y) y ∈ ball (E tip).chart.tip Q.R ∧
      (∀ᶠ y' in 𝓝 y, (F tip (graphPoint χ y')).im=0) := by
  let f := fun t : ℝ => (-sideSign tip)*(D.Z (-(t:ℂ))).im
  have ht₁ : 0<Q.t₁ := Q.t₀_pos.trans Q.t₀_lt_t₁
  have hσ : (-sideSign tip)*(-sideSign tip)=1 := by cases tip <;> norm_num [sideSign]
  have hWide := d8AxisFixedWidth_admissible Q
  have hInc := C.axisHeight_increment (t:=Q.t₀) (u:=Q.t₁)
    ⟨le_rfl,Q.t₀_lt_t₁.le⟩ ⟨Q.t₀_lt_t₁.le,le_rfl⟩ Q.t₀_lt_t₁.le
  have hI : d8AxisHeightSlack Q ≤ f Q.t₁-f Q.t₀ := by
    simpa only [d8AxisHeightSlack,f,mul_sub] using hInc
  have hEnd : f Q.t₀+d8AxisFixedWidth Q < f Q.t₁ := by linarith only [hI,hWide.1,hWide.2]
  have hStart : f 0 < (-sideSign tip)*y := by
    have hs : f 0 = -b := by
      simp only [f,Complex.ofReal_zero,neg_zero,C.zero,hTip]
      cases tip <;> simp [sideSign]
    rw [hs]
    cases tip
    · simpa only [sideSign,Bool.false_eq_true,if_false,neg_neg,one_mul] using hy.1
    · simp only [sideSign,if_true,neg_one_mul]
      linarith only [hy.2]
  have hSide : (-sideSign tip)*y < f Q.t₀+d8AxisFixedWidth Q := by
    cases tip
    · have hh : y<d8ActualStoppedLensSeam E Q false := hHeight
      simpa [d8ActualStoppedLensSeam,hZ,sideSign,f] using hh
    · have hh : d8ActualStoppedLensSeam E Q true<y := hHeight
      simp only [d8ActualStoppedLensSeam,if_true,d8ConjugateChartFn,map_neg,
        Complex.conj_ofReal,Complex.conj_im,hZ] at hh
      simp only [f,sideSign,if_true,neg_one_mul]
      linarith only [hh]
  have hLast : (-sideSign tip)*y < f Q.t₁ := hSide.trans hEnd
  have hC : ContinuousOn f (Icc 0 Q.t₁) := by
    have hMap : Continuous (fun s : ℝ => -(s:ℂ)) := Complex.continuous_ofReal.neg
    intro r hr
    have hMem : -(r:ℂ)∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hr.1]
      exact hr.2.trans Q.t₁_lt_S.le
    have hMapAt : Tendsto (fun s : ℝ => -(s:ℂ)) (𝓝 r) (𝓝 (-(r:ℂ))) := hMap.continuousAt
    have hZAt : Tendsto D.Z (𝓝 (-(r:ℂ))) (𝓝 (D.Z (-(r:ℂ)))) :=
      (C.inverse _ hMem).1.continuousAt
    have h1 : ContinuousAt (D.Z ∘ fun s : ℝ => -(s:ℂ)) r := hZAt.comp hMapAt
    have h2 : ContinuousAt (fun t : ℝ => (D.Z (-(t:ℂ))).im) r :=
      Complex.continuous_im.continuousAt.comp h1
    exact (continuousAt_const.mul h2).continuousWithinAt
  have hReal (v : ℝ) (hv : (-sideSign tip)*v∈Ioo (f 0) (f Q.t₁)) :
      ∃ s∈Ioo 0 Q.t₁, cartPoint (χ v) v = D.Z (-(s:ℂ)) := by
    obtain ⟨s,hs,hEq⟩ := isPreconnected_Icc.intermediate_value
      (show (0:ℝ)∈Icc 0 Q.t₁ from ⟨le_rfl,ht₁.le⟩) (show Q.t₁∈Icc 0 Q.t₁ from ⟨ht₁.le,le_rfl⟩)
      hC (Ioo_subset_Icc_self hv)
    have hs' : s∈Ioo 0 Q.t₁ := by
      refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
      · intro he
        exact (ne_of_lt hv.1) (by simpa only [←he] using hEq)
      · intro he
        exact (ne_of_gt hv.2) (by simpa only [he] using hEq)
    have hK := hAxis s ⟨hs.1,hs.2.trans Q.t₁_lt_S.le⟩
    have hIm : (D.Z (-(s:ℂ))).im=v := by
      change (-sideSign tip)*(D.Z (-(s:ℂ))).im=(-sideSign tip)*v at hEq
      have hn : -sideSign tip≠0 := by cases tip <;> norm_num [sideSign]
      exact mul_left_cancel₀ hn hEq
    refine ⟨s,hs',Complex.ext ?_ ((cartPoint_im _ _).trans hIm.symm)⟩
    change ((D.Z (-(s:ℂ))).im∈Icc (-b) b ∧ (D.Z (-(s:ℂ))).re=χ (D.Z (-(s:ℂ))).im) at hK
    rw [cartPoint_re,hIm.symm]
    exact hK.2.symm
  obtain ⟨t,ht,he⟩ := hReal y ⟨hStart,hLast⟩
  have htS : t<Q.S := ht.2.trans Q.t₁_lt_S
  have hDisk : -(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1.le]
    exact htS.le
  refine ⟨t,⟨ht.1,htS⟩,he,?_,?_⟩
  · rw [he]
    exact (D.right _ hDisk).1
  · have hcv : Tendsto (fun v : ℝ => (-sideSign tip)*v) (𝓝 y) (𝓝 ((-sideSign tip)*y)) :=
      (continuous_const.mul continuous_id).continuousAt
    filter_upwards [hcv.eventually (Ioo_mem_nhds hStart hLast)] with v hv
    obtain ⟨r,hr,hv'⟩ := hReal v hv
    have hm : -(r:ℂ)∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hr.1.le]
      exact (hr.2.trans Q.t₁_lt_S).le
    have hg : graphPoint χ v=cartPoint (χ v) v := by
      simp only [graphPoint,cartPoint] <;> ring
    rw [hg,hv',C.right _ hm]
    simp

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_K_axis_admission_of_strict_stop_height
