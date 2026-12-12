import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIActualInsideCutExactNegativeAxis
import Nuttall.DeficitIActualInternalAiryOriginalVerticalExclusion

namespace Nuttall.DeficitI

open Complex Set Metric CurvedRoot TruncatedDeformation LensCommonCollar
open LensPhysicalOrientation LensHorizontalOverlap LensActualEndpointSupport LensEndpointActualLift
open RightStripBoundary RightStripGlobalGraph

noncomputable section
set_option autoImplicit false

private theorem inside_cut_eq_clipped_negative_axis_of_center
    (Q : Scales) (tip : Bool) {A : ℂ} {a b ρ : ℝ} {χ : ℝ→ℝ}
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hCenter : A=cartPoint a (if tip then b else -b))
    (hρ : 0<ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hb : 0<b) (hEnds : χ (-b)=a ∧ χ b=a) (hχ : ContinuousOn χ (Icc (-b) b))
    (hK : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ)
    (hSingle : ∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ}={v}) :
    curvedCut b χ ∩ ball A ρ =
      d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ ball A ρ := by
  subst A
  have hs : sideSign tip = (if tip then (1:ℝ) else -1) := by cases tip <;> rfl
  rw [hs] at C
  exact actual_inside_cut_eq_clipped_negative_axis Q tip D C
    hρ hR hS hdhi hC hCut hb hEnds hχ hK hSingle

/-- Both localized calendar identifications use exactly the stored native
frame. The singleton cut/circle theorem and the quantitative outward
velocity estimates are inputs, not a second choice of chart or disk. -/
theorem D10ActualNativeGeometry.axis_and_short_vertical_calendar_receipts
    {Q : Scales} {dlo dhi X ρ R₀ speed count μ : ℝ}
    {p : PhaseParameterVector} {circle : Bool → ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0 < ρ) (hR : 2*ρ ≤ Q.R) (hS : Q.U*(2*ρ) ≤ Q.S)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁) (hCut : Q.C₁*ρ ≤ Q.S)
    (hb : 0 < p 1) (hμ : 0 < μ) (hCurv : Q.K*(2*ρ) < μ/Q.V) :
    let E := J.contour.E
    let D := fun tip => (J.frame tip).D
    let χ := LensEndpointActualLift.supportCut p X
    (χ (-(p 1))=p 0 ∧ χ (p 1)=p 0) →
    ContinuousOn χ (Icc (-(p 1)) (p 1)) →
    (∀ tip, ∃ v : ℂ, curvedCut (p 1) χ ∩
      {z : ℂ | ‖z-(E tip).chart.tip‖=ρ} = {v}) →
    (∀ tip, μ*‖(D tip).Z₁ 0‖≤(-(D tip).Z₁ 0).re) →
    (∀ tip, curvedCut (p 1) χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ) ∧
    (∀ tip, ∀ t∈Ioc 0 (E tip).ρ,
      (E tip).chart.tip+(E tip).o*(t:ℂ) ∉ d8InternalAirySectorInterfaces (D tip) Q.C₁ (E tip).ρ) := by
  intro E D χ hEnds hχ hSingle hVelocity
  constructor
  · intro tip
    rw [show (E tip).ρ=ρ from (J.frame tip).radius]
    have hCenter : (E tip).chart.tip = cartPoint (p 0) (if tip then p 1 else -(p 1)) := by
      rw [show (E tip).chart.tip=d8CircleCenter (p 0) (p 1) tip from (J.frame tip).center]
      cases tip <;> apply Complex.ext <;>
        simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.add_re,
          Complex.add_im,Complex.mul_re,Complex.mul_im]
    have hK (t : ℝ) (ht : t ∈ Icc 0 Q.S) : (D tip).Z (-(t:ℂ)) ∈ curvedCut (p 1) χ := by
      change (J.frame tip).D.Z (-(t:ℂ)) ∈ curvedCut (p 1) (LensEndpointActualLift.supportCut p X)
      exact (J.frame tip).axisCut t ht
    exact inside_cut_eq_clipped_negative_axis_of_center Q tip (D tip) (J.frame tip).C
      hCenter hρ hR hS hdhi hC hCut hb hEnds hχ hK (hSingle tip)
  · intro tip t ht
    have he : (E tip).ρ=ρ := (J.frame tip).radius
    rw [he] at ht
    rw [he,show (E tip).o=(if tip then I else -I) from (J.frame tip).orientation]
    have H := actual_internalAiry_outgoing_original_segment_no_contact Q tip
      (D tip) (J.frame tip).C hρ hμ (hVelocity tip) hR hS hCurv hCut ht
    cases tip
    · simpa [E,D,D10ActualNativeGeometry.contour,sideSign,mul_comm,neg_mul,mul_neg] using H
    · simpa [E,D,D10ActualNativeGeometry.contour,sideSign,mul_comm] using H

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.axis_and_short_vertical_calendar_receipts
