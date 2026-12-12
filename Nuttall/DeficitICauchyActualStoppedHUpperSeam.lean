import Nuttall.DeficitICauchyActualStoppedHAllOffsets
import Nuttall.DeficitICauchyActualUpperOldRailsProfile

/-! The same global H through the true upper fixed stop in original
physical height. The checked upper old-bank comparison supplies its
label to the shared all-offset argument, with no row conjugation. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensGlobalBlend
open scoped Topology Classical

set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem d8ActualStoppedUpperSeam_selector_eq_middle
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) {ρ : ℝ}
    (C : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
      (E true).chart.Z (Z₁ true) 1)
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E true).chart.Z (-(t:ℂ))).im=(E true).chart.Z (-(t:ℂ)))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η)
    (hCentral :
      ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*d8AxisFixedWidth Q <
        -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-4*d8AxisFixedWidth Q) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q true),
      ∃ a b : ℝ, a<0 ∧ 0<b ∧ G false y=χ y+a ∧ G true y=χ y+b ∧
        ∀ e : ℝ, e≠a → e≠0 → e≠b →
          let w := shiftedPoint χ y e
          (if d8ActualStoppedEndpointChartRegion E Q F true w then
            endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F true w)
           else none) = openedGraphLipRegion (G false) (G true) χ w := by
  intro G
  let width := d8AxisFixedWidth Q
  let Z := (E true).chart.Z
  let Zr := d8ConjugateChartFn Z
  let y₀ := (Zr (-(Q.t₀:ℂ))).im
  let l := y₀+width
  let m := y₀+2*width
  let r := y₀+4*width
  let rL := ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*width
  let χr := fun t => χ (-t)
  let x (j : Bool) t := d8ActualOldHorizontalBank Q Z true j ρ (-t)
  let J (j : Bool) t := joinedPhysical l r m width ρ j χr (x j) (-t)
  have hW : 0<width := (d8AxisFixedWidth_admissible Q).1
  have hrl : -r< -l := by dsimp only [l,r]; linarith only [hW]
  have hCr : rL< -r := by
    dsimp only [rL,r,y₀,Zr,Z,width]
    linarith only [hCentral]
  have hSeam : d8ActualStoppedLensSeam E Q true = -l := by
    change -y₀-width= -(y₀+width)
    ring
  rw [hSeam]
  have hLocal := d8ActualUpper_fixedStop_admit_axisStrip C χ hχ hρ
  change ∀ᶠ y in 𝓝 (-l), y∈axisHeights Q Z ∧
    ∃ a b : ℝ, a∈Icc (-Q.η) Q.η ∧ b∈Icc (-Q.η) Q.η ∧ a<0 ∧ 0<b ∧
      J false y=χ y+a ∧ J true y=χ y+b ∧
      signedHeight (F true) χ (-sideSign true) y a= -(Q.c₁*ρ) ∧
      signedHeight (F true) χ (-sideSign true) y b=Q.c₁*ρ ∧
      ∀ e∈Icc a b, (F true (shiftedPoint χ y e)).re<0 ∧
        2*(Q.C₁*ρ)<‖F true (shiftedPoint χ y e)‖ at hLocal
  have C' : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
      (E true).chart.Z (Z₁ true) (sideSign true) := C
  filter_upwards [hLocal,Ioi_mem_nhds hrl] with y hy hyr
  obtain ⟨hy, a, b, ha, hb, ha₀, hb₀, hJ₀, hJ₁, hA, hB, hSafe⟩ := hy
  have hyr' : -r<y := hyr
  have hNot : ¬y≤rL := not_le_of_gt (hCr.trans hyr')
  have hJ (j : Bool) : G j y = J j y := by
    change (if y≤rL then _ else if -r≤y then J j y else _) = J j y
    simp only [if_neg hNot,if_pos hyr'.le]
  have hCompare : ∀ e∈Icc (-Q.η) Q.η, e≠a → e≠0 → e≠b →
      let z := shiftedPoint χ y e
      (F true z).re<0 → 2*(Q.C₁*ρ)≤‖F true z‖ →
      endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F true z) =
        openedGraphLipRegion (G false) (G true) χ z := by
    intro e hη he₁ he₀ he₂ w hRe hRad
    have h := d8ActualUpperOldRails_profile_eq_graph_in_strip C χ hχ hy hρ.1 hSmall
      ha hb hη he₁ he₀ he₂ hJ₀ hJ₁ hA hB hRe hRad
    have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
    have hProfile : endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F true w) =
        openedGraphLipRegion (J false) (J true) χ w := h
    have hGF : G false w.im = J false w.im := by rw [hw]; exact hJ false
    have hGT : G true w.im = J true w.im := by rw [hw]; exact hJ true
    refine hProfile.trans ?_
    simp only [openedGraphLipRegion,hGF,hGT]
  refine ⟨a,b,ha₀,hb₀,(hJ false).trans hJ₀,(hJ true).trans hJ₁,?_⟩
  exact d8ActualStopped_axisHeight_all_offset_labels E Q F F₁ F₂ Z₁ true χ C'
    hχ hy hρ hSmall hTiny hOffset G ha hb ((hJ false).trans hJ₀) ((hJ true).trans hJ₁) hA hB hSafe hCompare

/-- Pointwise equality of the same physical H across the upper
switch, away from the two true lip points, the cut and disks. -/
theorem d8ActualStoppedH_upperSeam_matches_raw_even_when_switches
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) {ρ : ℝ}
    (C : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
      (E true).chart.Z (Z₁ true) 1)
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E true).chart.Z (-(t:ℂ))).im=(E true).chart.Z (-(t:ℂ)))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η)
    (hCentral :
      ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*d8AxisFixedWidth Q <
        -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-4*d8AxisFixedWidth Q)
    (hOrder : d8ActualStoppedLensSeam E Q false<d8ActualStoppedLensSeam E Q true)
    (n p : ℕ) (a b u h R lam d ε : ℝ) (c : Fin p → ℂ) (ell : ℂ) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q true),
      ∃ l r : ℝ, l<0 ∧ 0<r ∧ G false y=χ y+l ∧ G true y=χ y+r ∧
        ∀ e : ℝ, e≠l → e≠0 → e≠r → let w := shiftedPoint χ y e
          (∀ tip : Bool, (E tip).ρ≤‖w-(E tip).chart.tip‖) →
          d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell w =
            d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
              (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro G
  have hU := d8ActualStoppedUpperSeam_selector_eq_middle E Q F F₁ F₂ Z₁ χ
    C hχ hρ hSmall hTiny hOffset hCentral
  filter_upwards [hU,Ioi_mem_nhds hOrder] with y hy hy₁
  obtain ⟨l,r,hl,hr,hG₀,hG₁,H⟩ := hy
  refine ⟨l,r,hl,hr,hG₀,hG₁,?_⟩
  intro e heL he₀ heR w hDisk
  have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
  have hyL : d8ActualStoppedLensSeam E Q false<w.im := by rw [hw]; exact hy₁
  have hLabel : d8ActualStoppedOuterLensLabel E Q ρ F χ w =
      openedGraphLipRegion (G false) (G true) χ w := by
    by_cases hwU : d8ActualStoppedLensSeam E Q true<w.im
    · have hLo : ¬ w.im<d8ActualStoppedLensSeam E Q false := not_lt_of_ge hyL.le
      simpa only [d8ActualStoppedOuterLensLabel,if_neg hLo,if_pos hwU] using H e heL he₀ heR
    · exact d8ActualStoppedOuterLensLabel_middle E Q F ρ χ ⟨hyL.le,le_of_not_gt hwU⟩
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hDisk,hLabel]

end Nuttall.DeficitI
