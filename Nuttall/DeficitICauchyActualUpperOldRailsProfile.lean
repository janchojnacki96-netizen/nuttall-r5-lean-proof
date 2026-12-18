import Nuttall.DeficitICauchyActualFixedStopAxisStrip
import Nuttall.DeficitICauchyJoinedEndpointStripLabels

/-! Exact reflection of the horizontal comparison at the actual upper
stop. Only the chart and its height are reflected; neither the
physical row, coefficient vector, nor its normalization is changed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology ComplexConjugate

set_option autoImplicit false

private theorem upperStoppedReference_shift
    (F : ℂ → ℂ) (χ : ℝ → ℝ) (y e : ℝ) :
    d8ConjugateChartFn F (shiftedPoint (fun u => χ (-u)) (-y) e) =
      conj (F (shiftedPoint χ y e)) := by
  have he : shiftedPoint (fun u => χ (-u)) (-y) e = conj (shiftedPoint χ y e) := by
    simp only [shiftedPoint, d8GraphPoint_reflectHeight χ y, map_add, Complex.conj_ofReal]
  rw [he]
  simp only [d8ConjugateChartFn,Complex.conj_conj]

private theorem upperStoppedReference_signedHeight
    (F : ℂ → ℂ) (χ : ℝ → ℝ) (y e : ℝ) :
    signedHeight (d8ConjugateChartFn F) (fun u => χ (-u)) (-sideSign false) (-y) e =
      signedHeight F χ (-sideSign true) y e := by
  simp only [signedHeight,horizontalHeight,upperStoppedReference_shift,Complex.conj_im]
  norm_num [sideSign]

private theorem upperStoppedReference_horizontalRegion
    (μ : ℝ) (v : ℂ) :
    endpointHorizontalStripRegion true μ v =
      endpointHorizontalStripRegion false μ (conj v) := by
  simp only [endpointHorizontalStripRegion_eq_signed_height,Complex.conj_im]
  norm_num [sideSign]

set_option maxHeartbeats 1050000 in
/-- The already checked lower-reference comparison evaluates the
literal original upper joined graph. Reference height `-y` and the
conjugated chart do not change the physical side label. -/
theorem d8ActualUpperOldRails_profile_eq_graph_in_strip
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart Q A F F₁ F₂ Z Z₁ 1) (χ : ℝ → ℝ)
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ y a e b : ℝ} (hy : y∈axisHeights Q Z) (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (ha : a∈Icc (-Q.η) Q.η) (hb : b∈Icc (-Q.η) Q.η) (he : e∈Icc (-Q.η) Q.η)
    (heA : e≠a) (he0 : e≠0) (heB : e≠b) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth Q
    let y₀ := (Zr (-(Q.t₀:ℂ))).im
    let l := y₀+w
    let m := y₀+2*w
    let r := y₀+4*w
    let χr := fun u => χ (-u)
    let x := fun (right : Bool) t => d8ActualOldHorizontalBank Q Z true right ρ (-t)
    let J := fun right => joinedPhysical l r m w ρ right χr (x right)
    let g := fun right ty => J right (-ty)
    g false y=χ y+a → g true y=χ y+b →
    signedHeight F χ (-sideSign true) y a= -(Q.c₁*ρ) →
    signedHeight F χ (-sideSign true) y b=Q.c₁*ρ →
    let z := shiftedPoint χ y e
    (F z).re<0 → 2*(Q.C₁*ρ)≤‖F z‖ →
    endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F z) =
      openedGraphLipRegion (g false) (g true) χ z := by
  intro Zr w y₀ l m r χr x J g hL hR hA hB z hRe hRad
  have C := d8Chart_conjugate D
  have B := C.horizontalStrip_of_axis χr (d8ConjChart_axisGraph hχ)
  have hyr : -y∈axisHeights Q Zr := by
    change -y∈axisHeights Q (d8ConjugateChartFn Z)
    rw [d8ConjChart_axisHeights]
    exact ⟨y,hy,rfl⟩
  have hLr : J false (-y)=χr (-y)+a := by simpa only [χr,g,neg_neg] using hL
  have hRr : J true (-y)=χr (-y)+b := by simpa only [χr,g,neg_neg] using hR
  have hAr : signedHeight (d8ConjugateChartFn F) χr (-sideSign false) (-y) a= -(Q.c₁*ρ) :=
    (upperStoppedReference_signedHeight F χ y a).trans hA
  have hBr : signedHeight (d8ConjugateChartFn F) χr (-sideSign false) (-y) b=Q.c₁*ρ :=
    (upperStoppedReference_signedHeight F χ y b).trans hB
  have H := d8JoinedPhysical_endpointHorizontal_labels_of_strip
    (lo := l) (hi := r) (mid := m) (width := w) (ρ := ρ) (xLeft := x false) (xRight := x true)
    false B hyr ha he hb (mul_pos Q.c₁_pos hρ) heA he0 heB hLr hRr hAr hBr
  dsimp only at H
  let zr := shiftedPoint χr (-y) e
  have hF : d8ConjugateChartFn F zr=conj (F z) := upperStoppedReference_shift F χ y e
  have hImR := H.2.2.1
  change (d8ConjugateChartFn F zr).im≠0 at hImR
  have hIm : (F z).im≠0 := by
    rw [hF,Complex.conj_im] at hImR
    exact fun h => hImR (by rw [h,neg_zero])
  have hRi : zr.im= -y := by simp [zr,shiftedPoint,graphPoint,Complex.mul_im]
  have hRr' : zr.re=χ y+e := by simp [zr,χr,shiftedPoint,graphPoint,Complex.mul_re]
  have hZi : z.im=y := by simp [z,shiftedPoint,graphPoint,Complex.mul_im]
  have hZr : z.re=χ y+e := by simp [z,shiftedPoint,graphPoint,Complex.mul_re]
  have hG : openedGraphLipRegion (J false) (J true) χr zr =
      openedGraphLipRegion (g false) (g true) χ z := by
    simp only [openedGraphLipRegion,hRi,hRr',hZi,hZr,g,χr,neg_neg]
  have hCompare : endpointHorizontalStripRegion false (Q.c₁*ρ) (d8ConjugateChartFn F zr) =
      openedGraphLipRegion (J false) (J true) χr zr := H.2.2.2
  rw [endpointTwoLipAngularRegion_profile_horizontal hρ Q.c₁_pos hSmall true hRad hRe hIm,
    upperStoppedReference_horizontalRegion,←hF,hCompare,hG]

end Nuttall.DeficitI
