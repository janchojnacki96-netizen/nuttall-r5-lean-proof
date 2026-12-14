import Nuttall.DeficitICauchyActualStoppedHUpperSeam
import Nuttall.DeficitICauchyActualStoppedHLowerSeam

namespace Nuttall.DeficitII
open Nuttall.DeficitI LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open Complex Set Filter
open scoped Topology
noncomputable section

theorem firstMode_upperSeam_outerLabel_eq_middle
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
    (hOrder : d8ActualStoppedLensSeam E Q false<d8ActualStoppedLensSeam E Q true) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q true),
      ∃ l r : ℝ, l<0 ∧ 0<r ∧ G false y=χ y+l ∧ G true y=χ y+r ∧
        ∀ e : ℝ, e≠l → e≠0 → e≠r → let w := shiftedPoint χ y e
          d8ActualStoppedOuterLensLabel E Q ρ F χ w =
            openedGraphLipRegion (G false) (G true) χ w := by
  intro G
  have hU := d8ActualStoppedUpperSeam_selector_eq_middle E Q F F₁ F₂ Z₁ χ
    C hχ hρ hSmall hTiny hOffset hCentral
  filter_upwards [hU,Ioi_mem_nhds hOrder] with y hy hy₁
  obtain ⟨l,r,hl,hr,hG₀,hG₁,H⟩ := hy
  refine ⟨l,r,hl,hr,hG₀,hG₁,?_⟩
  intro e heL he₀ heR w
  have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
  have hyL : d8ActualStoppedLensSeam E Q false<w.im := by rw [hw]; exact hy₁
  have hLabel : d8ActualStoppedOuterLensLabel E Q ρ F χ w =
      openedGraphLipRegion (G false) (G true) χ w := by
    by_cases hwU : d8ActualStoppedLensSeam E Q true<w.im
    · have hLo : ¬ w.im<d8ActualStoppedLensSeam E Q false := not_lt_of_ge hyL.le
      simpa only [d8ActualStoppedOuterLensLabel,if_neg hLo,if_pos hwU] using H e heL he₀ heR
    · exact d8ActualStoppedOuterLensLabel_middle E Q F ρ χ ⟨hyL.le,le_of_not_gt hwU⟩
  exact hLabel


theorem firstMode_lowerSeam_outerLabel_eq_middle
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (χ : ℝ → ℝ) {ρ : ℝ}
    (C : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (Z₁ false) (-1))
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E false).chart.Z (-(t:ℂ))).im=(E false).chart.Z (-(t:ℂ)))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η)
    (hOrder : d8ActualStoppedLensSeam E Q false<d8ActualStoppedLensSeam E Q true) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam E Q false),
      ∃ l r : ℝ, l<0 ∧ 0<r ∧ G false y=χ y+l ∧ G true y=χ y+r ∧
        ∀ e : ℝ, e≠l → e≠0 → e≠r → let w := shiftedPoint χ y e
          d8ActualStoppedOuterLensLabel E Q ρ F χ w =
            openedGraphLipRegion (G false) (G true) χ w := by
  intro G
  have hL := d8ActualStoppedLowerSeam_selector_eq_middle E Q F F₁ F₂ Z₁ χ
    C hχ hρ hSmall hTiny hOffset
  filter_upwards [hL,Iio_mem_nhds hOrder] with y hy hy₁
  obtain ⟨l,r,hl,hr,hG₀,hG₁,H⟩ := hy
  refine ⟨l,r,hl,hr,hG₀,hG₁,?_⟩
  intro e heL he₀ heR w
  have hw : w.im=y := by simp [w,shiftedPoint,graphPoint,Complex.mul_im]
  have hyU : w.im<d8ActualStoppedLensSeam E Q true := by rw [hw]; exact hy₁
  have hLabel : d8ActualStoppedOuterLensLabel E Q ρ F χ w =
      openedGraphLipRegion (G false) (G true) χ w := by
    by_cases hwL : w.im<d8ActualStoppedLensSeam E Q false
    · simpa only [d8ActualStoppedOuterLensLabel,if_pos hwL] using H e heL he₀ heR
    · exact d8ActualStoppedOuterLensLabel_middle E Q F ρ χ ⟨le_of_not_gt hwL,hyU.le⟩
  exact hLabel


end
end Nuttall.DeficitII
