import Nuttall.DeficitICauchyActualStoppedHCentralPanes
import Nuttall.DeficitIIFirstModeStoppedRow

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation
open Complex Set
noncomputable section

/-- On each true open central pane the literal first-mode stopped row
is its fixed raw branch, with exactly the same coefficient, scale and
normalization. This identity does not invoke a Part I weight or value. -/
theorem firstMode_stopped_H_eq_central_open_pane_raw
    (stop : D10ActualStoppedContour)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    {α β frameL frameR : ℝ} {right inner : Bool} {z : ℂ}
    (hρ : 0 < ρ) (hDisk : ∀ tip : Bool, (stop.E tip).ρ ≤ ‖z-(stop.E tip).chart.tip‖)
    (hz : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right inner) :
    let w := d8AxisFixedWidth stop.Q
    let rL := ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*w
    let rU := -(((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im+4*w)
    z.im ∈ Ioo rL rU →
      firstModeStoppedH stop n p a b u h R lam d ε ρ χ c ell z =
        firstModeLipRawRow n p a b u h R lam d ε χ c ell
          (if inner then some (!right) else none) z := by
  intro w rL rU hBand
  obtain ⟨hSeam,hGraph⟩ := d8ActualStoppedH_centralHeight_data stop.E stop.Q ρ χ hBand
  have hMiddle := d8ActualStoppedOuterLensLabel_middle stop.E stop.Q stop.F ρ χ hSeam
  dsimp only at hMiddle
  have hG : d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z =
      openedGraphLipRegion (fun y => χ y-ρ) (fun y => χ y+ρ) χ z := by
    rw [hMiddle]
    have hL : d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ false z.im = χ z.im-ρ := by
      simpa [LensHorizontalOverlap.sideSign,sub_eq_add_neg] using hGraph false
    have hR : d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ true z.im = χ z.im+ρ := by
      simpa [LensHorizontalOverlap.sideSign] using hGraph true
    simp only [openedGraphLipRegion,hL,hR]
  rw [firstModeStoppedH_outer stop n p a b u h R lam d ε ρ χ c ell hDisk, hG,
    d8ActualCentralMiddleOpenPane_label hρ hz]

end
end Nuttall.DeficitII
