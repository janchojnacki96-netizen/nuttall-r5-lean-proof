import Nuttall.DeficitID10ActualNativeAuxiliaryContacts
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyActualStoppedHEndpointModelGerm
import Nuttall.DeficitICauchyActualUniformOperatorGeometryInputs

namespace Nuttall.DeficitI

open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open RightStripBoundary RightStripGlobalGraph TruncatedDeformation
open LensHorizontalOverlap LensEndpointActualLift LensActualEndpointSupport LensGlobalBlend

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 3500000 in
/-- The native banks lie outside the two open disks. The own collar is
allowed to meet its disk at the stored first-exit radius. -/
theorem D10ActualNativeGeometry.native_bank_radius_lower
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0 < ρ) (hdhi : 0 < dhi) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hDepth : Q.V*Q.S ≤ p 1) (hMidRadius : ρ ≤ Q.my*Q.t₀) (hRadiusB : ρ < p 1) :
    ∀ bank tip z, z ∈ d8StoppedNativeBankCarrier J.contour.E J.N bank →
      (J.contour.E tip).ρ ≤ ‖z-(J.contour.E tip).chart.tip‖ := by
  let E := J.contour.E
  let Z := fun tip => (J.frame tip).D.Z
  have hA : (E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
  have hB : (E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
  have hUpper : Q.upper < Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hTips : 2*(p 1) ≤ ‖(E true).chart.tip-(E false).chart.tip‖ := by
    have h := Complex.im_le_norm ((E true).chart.tip-(E false).chart.tip)
    rw [Complex.sub_im,hA,hB] at h
    linarith only [h]
  intro bank tip z hz
  have hStock := d8ActualFixedWindow_middleData (ρ:=ρ) (J.frame true).C (J.frame false).C
    hA hB hDepth (supportCut p X) bank
  have hBand := (d8ActualFixedWindow_axis_anchors_and_middle_band
    (J.frame true).C (J.frame false).C hA hB).2.2
  have hCarrier := (J.labels bank).physical_lip_union_eq_model_middle hStock E
    (J.frame false).Z_eq (J.frame true).Z_eq ((J.frame false).collarStop _)
    ((J.frame true).collarStop _)
  let j := fun e => endpointLensUpper e bank
  let start := fun e => ((E e).collar (j e)).start
  let stop := fun e : Bool => if e then J.stopU bank else J.stopL bank
  have hModel (e : Bool) {l : ℂ} (hl : l∈modelSupport ρ Q.c₁ Q.C₁ (start e) (stop e) (j e)) :
      (E tip).ρ ≤ ‖Z e l-(E tip).chart.tip‖ := by
    have hStart := (J.frame e).bank bank
    have hStop : stop e ≤ Q.S := by
      cases e
      · exact (J.stops bank).1.2.le.trans hUpper.le
      · exact (J.stops bank).2.2.le.trans hUpper.le
    have hLo : 2*(Q.C₁*ρ) ≤ stop e := by
      cases e
      · exact (J.stopLower bank).1
      · exact (J.stopLower bank).2
    have hC : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
    have hlB := ((modelSupport_connected_disk_guards (j e) hρ Q.c₁_pos hC hSmall
      hStart.1 hStart.2.1.le hLo hStop).1 hl).1
    rw [show (E tip).ρ = ρ from (J.frame tip).radius]
    by_cases he : e = tip
    · subst tip
      rcases hl with (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩
      · rcases eq_or_lt_of_le hr.1 with heq|hlt
        · rw [← heq]
          exact hStart.2.2.2.2.1.ge
        · have hrS : r∈Icc 0 Q.S := ⟨hStart.1.le.trans hr.1,by
            linarith only [hr.2,hLo,hStop,mul_pos hC hρ]⟩
          exact (hStart.2.2.2.2.2.2.2.1 r hrS hlt).le
      · refine (actual_model_turn_parallel_outside_own_disk (J.frame e).D hρ hdhi hLarge hlB ?_).le
        change Q.C₁*ρ ≤ ‖lensPoint r (j e) (lensAlpha ρ Q.c₁ Q.C₁ r)‖
        rw [lensPoint_norm r (j e) _ ((mul_pos hC hρ).le.trans hr.1)]
        exact hr.1
      · refine (actual_model_turn_parallel_outside_own_disk (J.frame e).D hρ hdhi hLarge hlB ?_).le
        have hm := mul_pos Q.c₁_pos hρ
        have hsm := mul_le_mul_of_nonneg_right hSmall hρ.le
        have hmr : Q.c₁*ρ < r := by nlinarith only [hm,hsm,hr.1]
        rw [← lensBeta_polar_eq_horizontal _ _ (j e) hm.le hmr,
          lensPoint_norm r (j e) _ (hm.trans hmr).le]
        linarith only [hr.1,mul_pos hC hρ]
    · have ht : 2*(p 1) ≤ ‖(E e).chart.tip-(E tip).chart.tip‖ := by
        cases e <;> cases tip
        · exact (he rfl).elim
        · simpa only [norm_sub_rev (E false).chart.tip (E true).chart.tip] using hTips
        · exact hTips
        · exact (he rfl).elim
      exact (actual_model_endpoint_outside_opposite_disk (J.frame e).C ht hDepth hRadiusB hlB).le
  change z∈(d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
    ⋃ k, (J.N bank k).closedSource at hz
  rw [hCarrier] at hz
  rcases hz with (⟨l,hl,rfl⟩|⟨l,hl,rfl⟩)|⟨y,hy,rfl⟩
  · exact hModel false hl
  · exact hModel true hl
  · have hh := hBand hy
    have hMid (g : ℝ → ℝ) :
        Q.my*Q.t₀ ≤ ‖graphPoint g y-(E tip).chart.tip‖ := by
      have hyI : (graphPoint g y).im = y := by simp [graphPoint,Complex.mul_im]
      cases tip
      · have h := Complex.im_le_norm (graphPoint g y-(E false).chart.tip)
        rw [Complex.sub_im,hyI,hB] at h
        linarith only [hh.1,h]
      · rw [norm_sub_rev]
        have h := Complex.im_le_norm ((E true).chart.tip-graphPoint g y)
        rw [Complex.sub_im,hyI,hA] at h
        linarith only [hh.2,h]
    rw [show (E tip).ρ = ρ from (J.frame tip).radius]
    exact hMidRadius.trans (hMid _)

theorem D10ActualNativeGeometry.native_bank_radius_lower_of_operator_radius
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hdhi : 0 < dhi) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hDepth : Q.V*Q.S ≤ p 1) (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax Q)) :
    ∀ bank tip z, z ∈ d8StoppedNativeBankCarrier J.contour.E J.N bank →
      (J.contour.E tip).ρ ≤ ‖z-(J.contour.E tip).chart.tip‖ := by
  obtain ⟨_,_,_,hMid,_,hOpp,_,_⟩ := d8OperatorRhoMax_allClearances Q hρ
  have hUpper : 0 < Q.upper := by
    unfold Scales.upper
    linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
  have hB : ρ < p 1 :=
    (hOpp.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self Q.S hUpper) Q.V_pos)).trans_le hDepth
  exact J.native_bank_radius_lower hρ.1 hdhi hSmall hLarge hDepth hMid.le hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_bank_radius_lower

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_bank_radius_lower_of_operator_radius
