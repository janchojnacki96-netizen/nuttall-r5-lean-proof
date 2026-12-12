import Nuttall.DeficitICauchyActualStoppedHSeamInterior
import Nuttall.DeficitICauchyActualStoppedHSeamRails

/-! Common all-offset comparison of actual endpoint and graph lens
labels at one admitted physical axis height. Each actual end
supplies its own model label comparison in the common strip. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Classical

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem d8ActualStopped_axisHeight_all_offset_labels
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) (χ : ℝ → ℝ) {ρ y a b : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(t:ℂ))).im=(E tip).chart.Z (-(t:ℂ)))
    (hy : y∈axisHeights Q (E tip).chart.Z)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η)
    (G : Bool → ℝ → ℝ)
    (ha : a∈Icc (-Q.η) Q.η) (hb : b∈Icc (-Q.η) Q.η)
    (hG₀ : G false y=χ y+a) (hG₁ : G true y=χ y+b)
    (hA : signedHeight (F tip) χ (-sideSign tip) y a= -(Q.c₁*ρ))
    (hB : signedHeight (F tip) χ (-sideSign tip) y b=Q.c₁*ρ)
    (hSafe : ∀ e∈Icc a b, (F tip (shiftedPoint χ y e)).re<0 ∧
      2*(Q.C₁*ρ)<‖F tip (shiftedPoint χ y e)‖)
    (hCompare : ∀ e∈Icc (-Q.η) Q.η, e≠a → e≠0 → e≠b →
      let z := shiftedPoint χ y e
      (F tip z).re<0 → 2*(Q.C₁*ρ)≤‖F tip z‖ →
      endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z) =
        openedGraphLipRegion (G false) (G true) χ z) :
    ∀ e : ℝ, e≠a → e≠0 → e≠b → let z := shiftedPoint χ y e
      (if d8ActualStoppedEndpointChartRegion E Q F tip z then
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)
       else none) = openedGraphLipRegion (G false) (G true) χ z := by
  intro e he₁ he₀ he₂ z
  have B := C.horizontalStrip_of_axis χ hχ
  have hzI : z.im=y := by simp [z,shiftedPoint,graphPoint,Complex.mul_im]
  have hzR : z.re=χ y+e := by simp [z,shiftedPoint,graphPoint,Complex.mul_re]
  by_cases he : e∈Icc a b
  · have hη : e∈Icc (-Q.η) Q.η := ⟨ha.1.trans he.1,he.2.trans hb.2⟩
    have hRail := d8ActualOverlap_betweenRails_abs_le B hy ha hb he hA hB
    have hAdmit := d8ActualOverlap_admit_endpoint_chart E Q F F₁ F₂ Z₁ tip χ
      C hχ hy hρ hη hRail
    rw [if_pos hAdmit]
    exact hCompare e hη he₁ he₀ he₂ (hSafe e he).1 (hSafe e he).2.le
  have hExt : openedGraphLipRegion (G false) (G true) χ z=none := by
    have hOut : e<a ∨ b<e := by
      by_contra! H
      exact he ⟨H.1,H.2⟩
    have hOut' : z.re<G false z.im ∨ G true z.im<z.re := by
      rw [hzI,hzR,hG₀,hG₁]
      rcases hOut with H|H
      · exact Or.inl (by linarith only [H])
      · exact Or.inr (by linarith only [H])
    simp only [openedGraphLipRegion,if_pos hOut']
  rw [hExt]
  by_cases hAdmit : d8ActualStoppedEndpointChartRegion E Q F tip z
  · rw [if_pos hAdmit]
    by_contra hActive
    have hy' : z.im∈axisHeights Q (E tip).chart.Z := hzI.symm ▸ hy
    have hRad := (d8ActualEndpoint_axisChart_beyondTurn E Q F F₁ F₂ Z₁ tip C
      hy' hAdmit hTiny).le
    have hAbs := d8ActualEndpoint_activeHorizontalLabel_strip_offset E Q F F₁ F₂ Z₁ χ tip C
      hχ hy' hρ.1 hSmall hAdmit hRad hActive
    have hE : χ y+e-χ y=e := by ring
    rw [hzI,hzR,hE] at hAbs
    have hη : e∈Icc (-Q.η) Q.η := abs_le.mp (hAbs.trans hOffset)
    have hRe := (endpoint_activeProfile_re_neg_abs_im_lt hρ.1 Q.c₁_pos hSmall tip hRad hActive).1
    exact hActive ((hCompare e hη he₁ he₀ he₂ hRe hRad).trans hExt)
  · exact if_neg hAdmit

end Nuttall.DeficitI
