import Nuttall.DeficitIActualAugmentedCrossFamilyEvents
import Nuttall.DeficitIActualInternalAiryAxisClippedParam

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot LensCommonCollar TruncatedDeformation
noncomputable section

/-- A selected nonnegative Airy axis of the actual augmented contour,
away from the finite calendar, has a strict physical/model chart
coordinate and is off old K and both short original vertical pieces.
The chart and calendar are not reselected by this adapter. -/
theorem actual_regular_auxiliary_Airy_axis_physical_admission
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ L Z₁ : Bool → ℂ → ℂ) {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (tip : Bool) (bank : Option Bool) {b : ℝ} {χ : ℝ → ℝ} (Y : Set ℝ)
    (hρR : (E tip).ρ ≤ Q.R) (hdhi : 0 < dhi tip) (hC : 2*dhi tip ≤ Q.C₁)
    (hS : Q.C₁*(E tip).ρ ≤ Q.S)
    (hGap : 2*(E tip).ρ ≤ ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hRad : (E (!tip)).ρ = (E tip).ρ) (hB : (E tip).ρ < b)
    (hTip : (E tip).chart.tip.im = if tip then b else -b) :
    let e := actualInternalAiryDirection (actualAuxAiryDirection bank)
    let A := (E tip).chart.tip
    let B := d8InternalAiryUnitAxis (D tip) e Q.C₁ (E tip).ρ
    A.im ∈ Y →
    (∀ z∈B, ‖z-A‖=(E tip).ρ → z.im∈Y) →
    (∀ z∈B, z∈curvedCut b χ → z.im∈Y) →
    (∀ t z, z∈B → z∈actualOriginalVerticalDiskPiece E t → z.im∈Y) →
    ∀ w∈B, w.im∉Y →
      ∃ s : ℝ, 0<s ∧ s<Q.S ∧ w=(D tip).Z (e*(s:ℂ)) ∧
        F tip w=e*(s:ℂ) ∧ F tip w∈ball (0:ℂ) Q.S ∧
        w∈ball A Q.R ∧ ‖w-A‖<(E tip).ρ ∧
        (E (!tip)).ρ<‖w-(E (!tip)).chart.tip‖ ∧ w.im≠0 ∧
        w∉curvedCut b χ ∧ ∀ t, w∉actualOriginalVerticalDiskPiece E t := by
  intro e A B hTipY hSphereY hKY hVY w hw hy
  have hUE : ‖e‖=1 := by
    change ‖actualInternalAiryDirection (actualAuxAiryDirection bank)‖=1
    cases bank with
    | none => simp [actualAuxAiryDirection, actualInternalAiryDirection]
    | some k => exact cauchyAiryLensDirection_unit k
  obtain ⟨t,ht,hT,hImage⟩ :=
    actual_internalAiry_unitAxis_exact_parameter_clip (D tip) e hUE
      (E tip).ρ_pos hdhi hC hS
  have hI : w∈(fun s : ℝ => (D tip).Z (e*(s:ℂ))) '' Icc 0 t := by
    change w∈d8InternalAiryUnitAxis (D tip) e Q.C₁ (E tip).ρ at hw
    exact hImage ▸ hw
  obtain ⟨s,hs,he⟩ := hI
  have hs₀ : 0<s := by
    apply lt_of_le_of_ne hs.1
    intro h
    have h' : w=A := by
      rw [←he]
      change (D tip).Z (e*(s:ℂ))=A
      rw [←h,Complex.ofReal_zero,mul_zero]
      exact (D tip).zero
    exact hy (by simpa only [h'] using hTipY)
  have hsS : s<Q.S := hs.2.trans_lt (ht.2.trans_le hS)
  have hNorm : ‖e*(s:ℂ)‖=s := by
    rw [norm_mul,hUE,one_mul,Complex.norm_of_nonneg hs.1]
  have hM : e*(s:ℂ)∈ball (0:ℂ) Q.S := by
    rw [mem_ball,dist_zero_right,hNorm]
    exact hsS
  have hFw : F tip w=e*(s:ℂ) := by
    rw [←he]
    exact (C tip).right _ (ball_subset_closedBall hM)
  have hD₀ : ‖w-A‖≤(E tip).ρ := by
    have hh : w∈closedBall A (E tip).ρ := hw.2
    simpa only [mem_closedBall,dist_eq_norm] using hh
  have hD : ‖w-A‖<(E tip).ρ := lt_of_le_of_ne hD₀ (fun h => hy (hSphereY w hw h))
  have hW : w∈ball A Q.R := by
    rw [mem_ball,dist_eq_norm]
    exact hD.trans_le hρR
  have hOther : (E (!tip)).ρ<‖w-(E (!tip)).chart.tip‖ := by
    have hh := norm_add_le (A-w) (w-(E (!tip)).chart.tip)
    rw [sub_add_sub_cancel, norm_sub_rev A w] at hh
    rw [hRad]
    change 2*(E tip).ρ≤‖A-(E (!tip)).chart.tip‖ at hGap
    linarith only [hD,hGap,hh]
  have hIm : w.im≠0 := by
    intro h0
    have hi : |(w-A).im|≤‖w-A‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im,h0,zero_sub,abs_neg] at hi
    have hA : |A.im|=b := by
      change |(E tip).chart.tip.im|=b
      rw [hTip]
      have hb : 0≤b := (E tip).ρ_pos.le.trans hB.le
      cases tip <;> simp [abs_of_nonneg hb]
    rw [hA] at hi
    linarith only [hi,hD,hB]
  exact ⟨s,hs₀,hsS,he.symm,hFw,hFw.symm ▸ hM,hW,hD,hOther,hIm,
    (fun h => hy (hKY w hw h)),fun t h => hy (hVY t w hw h)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_auxiliary_Airy_axis_physical_admission
