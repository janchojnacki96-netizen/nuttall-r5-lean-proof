import Nuttall.DeficitICauchyActualStoppedHAllOffsets
import Nuttall.DeficitICauchyActualFixedStopAxisStrip

/-! The literal lower endpoint selector and the actual joined-graph
selector agree across their fixed stop on each adjacent horizontal
face. This includes every exterior real offset, not just the strip
between the lifted chart rails, and excludes only the true three
contact points in each row. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensGlobalBlend
open scoped Topology Classical

set_option autoImplicit false

set_option maxHeartbeats 1750000 in
theorem d8ActualStoppedLowerSeam_selector_eq_middle
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) {ρ : ℝ}
    (C : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (Z₁ false) (-1))
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E false).chart.Z (-(t:ℂ))).im=(E false).chart.Z (-(t:ℂ)))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q false),
      ∃ a b : ℝ, a<0 ∧ 0<b ∧ G false y=χ y+a ∧ G true y=χ y+b ∧
        ∀ e : ℝ, e≠a → e≠0 → e≠b →
          let w := shiftedPoint χ y e
          (if d8ActualStoppedEndpointChartRegion E Q F false w then
            endpointTwoLipAngularRegion false (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F false w)
           else none) = openedGraphLipRegion (G false) (G true) χ w := by
  intro G
  let width := d8AxisFixedWidth Q
  let Z := (E false).chart.Z
  let y₀ := (Z (-(Q.t₀:ℂ))).im
  let l := y₀+width
  let m := y₀+2*width
  let r := y₀+4*width
  let x (j : Bool) := d8ActualOldHorizontalBank Q Z false j ρ
  let J (j : Bool) := joinedPhysical l r m width ρ j χ (x j)
  have hW : 0<width := (d8AxisFixedWidth_admissible Q).1
  have hlr : l<r := by dsimp only [l,r]; linarith only [hW]
  change ∀ᶠ y in 𝓝 l, _
  have hLocal := d8ActualLower_fixedStop_admit_axisStrip C χ hχ hρ
  change ∀ᶠ y in 𝓝 l, y∈axisHeights Q Z ∧
    ∃ a b : ℝ, a∈Icc (-Q.η) Q.η ∧ b∈Icc (-Q.η) Q.η ∧ a<0 ∧ 0<b ∧
      J false y=χ y+a ∧ J true y=χ y+b ∧
      signedHeight (F false) χ (-sideSign false) y a= -(Q.c₁*ρ) ∧
      signedHeight (F false) χ (-sideSign false) y b=Q.c₁*ρ ∧
      ∀ e∈Icc a b, (F false (shiftedPoint χ y e)).re<0 ∧
        2*(Q.C₁*ρ)<‖F false (shiftedPoint χ y e)‖ at hLocal
  have B := C.horizontalStrip_of_axis χ hχ
  have C' : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (Z₁ false) (sideSign false) := C
  filter_upwards [hLocal,Iio_mem_nhds hlr] with y hy hyr
  obtain ⟨hy, a, b, ha, hb, ha₀, hb₀, hJ₀, hJ₁, hA, hB, hSafe⟩ := hy
  have hyr' : y<r := hyr
  have hJ (j : Bool) : G j y = J j y := by
    change (if y≤r then J j y else _) = J j y
    exact if_pos hyr'.le
  have hCompare : ∀ e∈Icc (-Q.η) Q.η, e≠a → e≠0 → e≠b →
      let w := shiftedPoint χ y e
      (F false w).re<0 → 2*(Q.C₁*ρ)≤‖F false w‖ →
      endpointTwoLipAngularRegion false (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F false w) =
        openedGraphLipRegion (G false) (G true) χ w := by
    intro e hη he₁ he₀ he₂ w hRe hRad
    have H := d8JoinedPhysical_endpointHorizontal_labels_of_strip
      (lo := l) (hi := r) (mid := m) (width := width) (ρ := ρ)
      (xLeft := x false) (xRight := x true) false B hy ha hη hb
      (mul_pos Q.c₁_pos hρ.1) he₁ he₀ he₂ hJ₀ hJ₁ hA hB
    dsimp only at H
    have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
    have hGraph : openedGraphLipRegion (J false) (J true) χ w =
        openedGraphLipRegion (G false) (G true) χ w := by
      simp only [openedGraphLipRegion,hw,hJ false,hJ true]
    exact (endpointTwoLipAngularRegion_profile_horizontal hρ.1 Q.c₁_pos hSmall false
      hRad hRe H.2.2.1).trans (H.2.2.2.trans hGraph)
  refine ⟨a,b,ha₀,hb₀,(hJ false).trans hJ₀,(hJ true).trans hJ₁,?_⟩
  exact d8ActualStopped_axisHeight_all_offset_labels E Q F F₁ F₂ Z₁ false χ C'
    hχ hy hρ hSmall hTiny hOffset G ha hb ((hJ false).trans hJ₀) ((hJ true).trans hJ₁) hA hB hSafe hCompare

set_option maxHeartbeats 900000 in
/-- The single global H has one raw graph description on an entire
ordinary height neighborhood of the actual lower switch. The root,
two lips and actual disk boundaries are not moved or replaced. -/
theorem d8ActualStoppedH_lowerSeam_matches_raw_even_when_switches
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) {ρ : ℝ}
    (C : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (Z₁ false) (-1))
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E false).chart.Z (-(t:ℂ))).im=(E false).chart.Z (-(t:ℂ)))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η)
    (hOrder : d8ActualStoppedLensSeam E Q false<d8ActualStoppedLensSeam E Q true)
    (n p : ℕ) (a b u h R lam d ε : ℝ) (c : Fin p → ℂ) (ell : ℂ) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q false),
      ∃ l r : ℝ, l<0 ∧ 0<r ∧ G false y=χ y+l ∧ G true y=χ y+r ∧
        ∀ e : ℝ, e≠l → e≠0 → e≠r → let w := shiftedPoint χ y e
          (∀ tip : Bool, (E tip).ρ≤‖w-(E tip).chart.tip‖) →
          d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell w =
            d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
              (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro G
  have hL := d8ActualStoppedLowerSeam_selector_eq_middle E Q F F₁ F₂ Z₁ χ
    C hχ hρ hSmall hTiny hOffset
  filter_upwards [hL,Iio_mem_nhds hOrder] with y hy hy₁
  obtain ⟨l,r,hl,hr,hG₀,hG₁,H⟩ := hy
  refine ⟨l,r,hl,hr,hG₀,hG₁,?_⟩
  intro e heL he₀ heR w hDisk
  have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
  have hyU : w.im<d8ActualStoppedLensSeam E Q true := by rw [hw]; exact hy₁
  have hLabel : d8ActualStoppedOuterLensLabel E Q ρ F χ w =
      openedGraphLipRegion (G false) (G true) χ w := by
    by_cases hwL : w.im<d8ActualStoppedLensSeam E Q false
    · simpa only [d8ActualStoppedOuterLensLabel,if_pos hwL] using H e heL he₀ heR
    · exact d8ActualStoppedOuterLensLabel_middle E Q F ρ χ ⟨le_of_not_gt hwL,hyU.le⟩
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hDisk,hLabel]

end Nuttall.DeficitI
