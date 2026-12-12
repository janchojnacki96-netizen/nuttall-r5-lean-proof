import Nuttall.DeficitIActualEndpointProfileMarksAndNativeImage
import Nuttall.DeficitIActualRegularEndpointProfileSelectorHeight

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Exact regular endpoint-native admission. A source point on a
literal refined collar/turn/parallel has a strict model parameter,
both strict disk inequalities, and the actual endpoint-side selector
height. The endpoint-height exclusion is the chosen finite atlas
marks, not an unsupported assertion about the whole model arc. -/
theorem actual_refined_endpoint_profile_regular_admission
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M)
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi ρ b : ℝ} (tip right : Bool)
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip F F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, F z=L (z-(E tip).chart.tip))
    (hD : (E tip).chart.Z=D.Z)
    (hr : (E tip).ρ=ρ)
    (hdhi : 0<dhi) (hDhi : 2*dhi≤Q.C₁)
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hOpp : (E (!tip)).ρ<b)
    (stop : Bool→Bool→ℝ)
    (hTurn : 2*(Q.C₁*ρ) ≤ Q.S)
    (hStop : stop tip right ≤ Q.S)
    (hStopLo : 2*(Q.C₁*ρ) ≤ stop tip right)
    (hStopY : (D.Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam E Q tip)
    {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hCollarStop : ((E tip).collar (endpointLensUpper tip right)).stop = Q.C₁*ρ)
    (piece : Option Bool) (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop⊆marks)
    (j : D8StoppedArcIndex E M RR)
    (hParent : j.1=actualEndpointProfileParent tip right piece) {z : ℂ}
    (hY : z.im∉marks) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M RR) j
    z∈A.closedSource →
    ‖F z‖<Q.S ∧ D.Z (F z)=z ∧
    ‖F z‖≠Q.C₁*ρ ∧ ‖F z‖≠2*(Q.C₁*ρ) ∧
    (∀ k, (E k).ρ<‖z-(E k).chart.tip‖) ∧
    (if tip then d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false) := by
  intro A hz
  let side := endpointLensUpper tip right
  let start := ((E tip).collar side).start
  let stop₀ := stop tip right
  let B := actualEndpointProfileBounds E Q.C₁ ρ stop tip right piece
  let γ := actualEndpointProfileModelPoint ρ Q.c₁ Q.C₁ side piece
  have hρ : 0<ρ := by simpa only [hr] using (E tip).ρ_pos
  have hC₁ : 0<Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hRad : 0<Q.C₁*ρ := mul_pos hC₁ hρ
  have hCut : Q.C₁*ρ≤Q.S := le_trans (by linarith only [hRad]) hTurn
  have hiS : B.2≤Q.S := by
    cases piece with
    | none => exact hCut
    | some k => cases k <;> first | exact hTurn | exact hStop
  have hE := actualEndpointProfileEndpointHeights_mem E Q.C₁ ρ Q.c₁ stop tip right piece
  have hLo : (D.Z (γ B.1)).im∈marks := by rw [←hD]; exact hMarks hE.1
  have hHi : (D.Z (γ B.2)).im∈marks := by rw [←hD]; exact hMarks hE.2
  have hImage : z∈D.Z '' (γ '' Icc B.1 B.2) := by
    rw [←hD]
    exact actual_refined_endpoint_profile_closed_model_image E M RR ρ Q.c₁ Q.C₁ stop tip right piece
      N hCollarStop j hParent hz
  let lo' := match piece with
    | none => start | some false => Q.C₁*ρ | some true => 2*(Q.C₁*ρ)
  let hi' := match piece with
    | none => Q.C₁*ρ | some false => 2*(Q.C₁*ρ) | some true => stop₀
  have hInputs : hi' ≤ Q.S ∧ (D.Z (γ lo')).im∈marks ∧ (D.Z (γ hi')).im∈marks ∧
      z∈D.Z '' (γ '' Icc lo' hi') := by
    cases piece with
    | none => exact ⟨hiS,hLo,hHi,hImage⟩
    | some k =>
      cases k with
      | false => exact ⟨hiS,hLo,hHi,hImage⟩
      | true => exact ⟨hiS,hLo,hHi,hImage⟩
  obtain ⟨t,ht,hF₁,hNorm,hNear,hFar,hS,hLeft⟩ :=
    actual_endpoint_profile_cutoffs_avoid_at_regular_height D (start:=start) (stop:=stop₀) hρ Q.c₁_pos hC₁ hSmall
      ((E tip).collar side).start_pos.le
      side piece marks hY hInputs.1 hInputs.2.1 hInputs.2.2.1 hInputs.2.2.2
  change L (z-(E tip).chart.tip) = γ t at hF₁
  have hf : F z=γ t := (hF z).trans hF₁
  have hl : γ t∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,←hF₁]
    exact hS.le
  have hN : ‖γ t‖=t := (congrArg norm hF₁).symm.trans hNorm
  have hz' : D.Z (γ t)=z := by rwa [←hF₁]
  have hExit : piece=none → start∈Icc 0 (Q.C₁*ρ) ∧
      ‖D.Z (lensRay side start)-(E tip).chart.tip‖=ρ ∧ t∈Ioo start (Q.C₁*ρ) := by
    intro he
    subst piece
    have hStart : start≤Q.C₁*ρ := ht.1.le.trans ht.2.le
    have hJ := (E tip).join side
    rw [(E tip).side side] at hJ
    change (E tip).chart.Z (cauchyAiryLensDirection side*(start:ℂ)) = _ at hJ
    rw [LensEndpointActualExit.airyDirection_mul_eq_lensRay,hD] at hJ
    refine ⟨⟨((E tip).collar side).start_pos.le,hStart⟩,?_,ht⟩
    rw [hJ,←hr]
    exact cauchyCirclePoint_norm_sub_center (E tip).o_unit (E tip).ρ_pos.le _ _
  have hCont : piece≠none → Q.C₁*ρ≤t := by
    cases piece with
    | none => simp
    | some k =>
      intro _
      cases k
      · exact ht.1.le
      · exact (show Q.C₁*ρ≤2*(Q.C₁*ρ) by linarith only [hRad]).trans ht.1.le
  obtain ⟨hOwn,hOther⟩ := actual_regular_endpoint_profile_strict_both_disk_clearance D C hρ hdhi
    hDhi hCut hTips hDepth hOpp side piece hl hN hExit hCont
  have hCore : piece≠some true → t≤2*(Q.C₁*ρ) := by
    cases piece with
    | none =>
      intro _
      have h : t < Q.C₁*ρ := ht.2
      exact h.le.trans (show Q.C₁*ρ ≤ 2*(Q.C₁*ρ) by linarith only [hRad])
    | some k =>
      cases k
      · exact fun _ => ht.2.le
      · simp
  have hEnd : piece=some true → 2*(Q.C₁*ρ)≤t ∧ t<stop₀ ∧
      lensHorizontal (Q.c₁*ρ) side stop₀∈closedBall (0:ℂ) Q.S ∧
      ((E tip).chart.Z (lensHorizontal (Q.c₁*ρ) side stop₀)).im=d8ActualStoppedLensSeam E Q tip := by
    intro he
    subst piece
    have hM : Q.c₁*ρ<stop₀ := by
      have hsl : 2*(Q.C₁*ρ) ≤ stop₀ := hStopLo
      nlinarith only [hsl,hRad,mul_le_mul_of_nonneg_right hSmall hρ.le]
    have hM' : lensHorizontal (Q.c₁*ρ) side stop₀∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,← lensBeta_polar_eq_horizontal _ _ _ (mul_nonneg Q.c₁_pos.le hρ.le) hM,
        lensPoint_norm _ _ _ ((mul_nonneg Q.c₁_pos.le hρ.le).trans hM.le)]
      exact hStop
    exact ⟨ht.1.le,ht.2,hM',by rwa [hD]⟩
  have C' : Chart Q (E tip).chart.tip F F₁ F₂ (E tip).chart.Z D.Z₁ (sideSign tip) := by
    rw [hD]
    exact C
  have hSide := actual_regular_endpoint_profile_strict_selector_height E Q tip C' hρ hSmall hTiny
    side piece hl hN hCore hEnd
  rw [hD,hz'] at hSide
  refine ⟨by simpa only [hF] using hS,by simpa only [hF] using hLeft,
    by simpa only [hF] using hNear,by simpa only [hF] using hFar,?_,hSide⟩
  rw [hz'] at hOwn hOther
  intro k
  by_cases he : k=tip
  · subst k
    simpa only [hr] using hOwn
  · have hk : k=!tip := by cases k <;> cases tip <;> simp_all
    rw [hk]
    exact hOther

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_refined_endpoint_profile_regular_admission
