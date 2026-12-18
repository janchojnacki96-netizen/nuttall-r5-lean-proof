import Nuttall.DeficitICauchyActualStoppedH

/-! The same global H restricts to the four truly open central panes.
This pointwise comparison lets existing fixed-label B flux and C
ordinary-bank proofs use the single coefficient-indexed evaluator. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensPhysicalOrientation

set_option autoImplicit false

theorem d8ActualStoppedH_centralHeight_data
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (ρ : ℝ)
    (χ : ℝ → ℝ) {y : ℝ} :
    let w := d8AxisFixedWidth Q
    let rL := ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*w
    let rU := -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+4*w)
    y ∈ Ioo rL rU →
      y ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) ∧
      ∀ bank, d8ActualStoppedLensMiddleAbscissa E Q ρ χ bank y =
        χ y+LensHorizontalOverlap.sideSign bank*ρ := by
  intro w rL rU hy
  have hw : 0 < w := (d8AxisFixedWidth_admissible Q).1
  have hLo : d8ActualStoppedLensSeam E Q false < y := by
    have H := hy.1
    change ((E false).chart.Z (-(Q.t₀:ℂ))).im+w < y
    dsimp only [rL] at H
    linarith only [H,hw]
  have hHi : y < d8ActualStoppedLensSeam E Q true := by
    have H := hy.2
    change -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-w > y
    dsimp only [rU] at H
    linarith only [H,hw]
  exact ⟨⟨hLo.le, hHi.le⟩, fun bank => by
    have hlo : ¬ y ≤ rL := not_le_of_gt hy.1
    have hhi : ¬ rU ≤ y := not_le_of_gt hy.2
    dsimp only [rL,rU,w] at hlo hhi
    simp only [d8ActualStoppedLensMiddleAbscissa, d8LipMiddleAbscissa, if_neg hlo, if_neg hhi]⟩

/-- On each true central pane the one global H is exactly the row
used by the local physical flux. This equality does not move the
point or alter the upper normalization, source, or coefficient. -/
theorem d8ActualStoppedH_eq_centralPaneH
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    {α β frameL frameR : ℝ} {right inner : Bool} {z : ℂ}
    (hρ : 0 < ρ) (hDisk : ∀ tip : Bool, (E tip).ρ ≤ ‖z-(E tip).chart.tip‖)
    (hz : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right inner) :
    let w := d8AxisFixedWidth Q
    let rL := ((E false).chart.Z (-(Q.t₀:ℂ))).im+4*w
    let rU := -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im+4*w)
    z.im ∈ Ioo rL rU →
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z =
      d8ActualCentralMiddlePaneH n p a b u h R lam d ε χ c ell ρ α β frameL frameR z := by
  intro w rL rU hBand
  obtain ⟨hSeam,hGraph⟩ := d8ActualStoppedH_centralHeight_data E Q ρ χ hBand
  have hMiddle := d8ActualStoppedOuterLensLabel_middle E Q F ρ χ hSeam
  dsimp only at hMiddle
  have hG : d8ActualStoppedOuterLensLabel E Q ρ F χ z =
      openedGraphLipRegion (fun y => χ y-ρ) (fun y => χ y+ρ) χ z := by
    rw [hMiddle]
    have hL : d8ActualStoppedLensMiddleAbscissa E Q ρ χ false z.im = χ z.im-ρ := by
      simpa [LensHorizontalOverlap.sideSign,sub_eq_add_neg] using hGraph false
    have hR : d8ActualStoppedLensMiddleAbscissa E Q ρ χ true z.im = χ z.im+ρ := by
      simpa [LensHorizontalOverlap.sideSign] using hGraph true
    simp only [openedGraphLipRegion,hL,hR]
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hDisk, hG,
    d8ActualCentralMiddleOpenPane_label hρ hz]
  exact (d8ActualCentralMiddlePaneH_eq_raw n p a b u h R lam d ε χ c ell hρ hz).symm

end Nuttall.DeficitI
