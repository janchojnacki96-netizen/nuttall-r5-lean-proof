import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation LensHorizontalOverlap CurvedRoot
open scoped Topology
noncomputable section

/-- Every point off the genuine stopped carrier is either in exactly
one open Airy disk or strictly outside both (never on a circle).
In the exterior, the middle range includes both exact native seams.
On that closed height range neither true rail nor the old cut can
contain the point. The rail input is literal side incidence into the
same stopped lip, not a lens-selector identity. -/
theorem actual_stopped_H_off_carrier_physical_cases
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (Mlip : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (Lip : Bool → Set ℂ) (χ : ℝ→ℝ) {a b ρ : ℝ} {w : ℂ}
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (Mlip bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ = ρ) (hρb : ρ < b) (hb : 0 < b)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hOff : w ∉ ⋃ k, (d8StoppedContourSource E Mlip k).closedSource)
    (hOld : w ∉ range (physicalMomentPoint a b χ))
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hRail : ∀ y ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y ∈ Icc (-b) b ∧ ∀ side : Bool,
        cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ side y) y ∈ Lip side) :
    (∃ tip : Bool, ‖w-(E tip).chart.tip‖ < (E tip).ρ ∧
      (E (!tip)).ρ < ‖w-(E (!tip)).chart.tip‖) ∨
    ((∀ tip : Bool, (E tip).ρ < ‖w-(E tip).chart.tip‖) ∧
      ((∃ tip : Bool, if tip then d8ActualStoppedLensSeam E Q true < w.im
        else w.im < d8ActualStoppedLensSeam E Q false) ∨
       (w.im ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) ∧
        w.re ≠ χ w.im ∧ ∀ side : Bool, w.re ≠ d8ActualStoppedLensMiddleAbscissa E Q ρ χ side w.im))) := by
  rw [d8StoppedContour_closedSources_eq E Mlip Lip hLip] at hOff
  have hNoCircle (tip : Bool) : ‖w-(E tip).chart.tip‖ ≠ (E tip).ρ := by
    intro h
    exact hOff (Or.inl (mem_iUnion_of_mem tip (Or.inl h)))
  have hSep : ¬ (‖w-(E false).chart.tip‖ < (E false).ρ ∧
      ‖w-(E true).chart.tip‖ < (E true).ρ) := by
    rintro ⟨hL,hU⟩
    have hGap := Complex.abs_im_le_norm ((E true).chart.tip-(E false).chart.tip)
    have hImU : (E true).chart.tip.im=b := by simpa only [ite_true,cartPoint_im] using congrArg Complex.im (hTip true)
    have hImL : (E false).chart.tip.im= -b := by
      simpa only [Bool.false_eq_true,ite_false,cartPoint_im] using congrArg Complex.im (hTip false)
    rw [Complex.sub_im,hImU,hImL] at hGap
    rw [abs_of_nonneg (by linarith only [hb] : 0 ≤ b - -b)] at hGap
    have hTri := norm_sub_le (w-(E false).chart.tip) (w-(E true).chart.tip)
    have hEq : (w-(E false).chart.tip)-(w-(E true).chart.tip) =
        (E true).chart.tip-(E false).chart.tip := by ring
    rw [hEq] at hTri
    rw [hRadius false] at hL
    rw [hRadius true] at hU
    linarith only [hGap,hTri,hL,hU,hρb]
  rcases lt_or_gt_of_ne (hNoCircle false) with hL|hL
  · have hU : (E true).ρ < ‖w-(E true).chart.tip‖ := by
      rcases lt_or_gt_of_ne (hNoCircle true) with h|h
      · exact False.elim (hSep ⟨hL,h⟩)
      · exact h
    exact Or.inl ⟨false,hL,hU⟩
  rcases lt_or_gt_of_ne (hNoCircle true) with hU|hU
  · exact Or.inl ⟨true,hU,hL⟩
  have hDisk (tip : Bool) : (E tip).ρ < ‖w-(E tip).chart.tip‖ := by
    cases tip
    · exact hL
    · exact hU
  refine Or.inr ⟨hDisk,?_⟩
  by_cases hl : w.im < d8ActualStoppedLensSeam E Q false
  · exact Or.inl ⟨false,hl⟩
  by_cases hu : d8ActualStoppedLensSeam E Q true < w.im
  · exact Or.inl ⟨true,hu⟩
  have hy : w.im ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) :=
    ⟨le_of_not_gt hl,le_of_not_gt hu⟩
  obtain ⟨hyK,hR⟩ := hRail w.im hy
  have pEq {x : ℝ} (hx : w.re=x) : cartPoint x w.im = w := by
    apply Complex.ext
    · rw [cartPoint_re,←hx]
    · exact cartPoint_im x w.im
  refine Or.inr ⟨hy,?_,?_⟩
  · intro he
    apply hOld
    rw [physicalMomentPoint_range_eq hEnds]
    apply Or.inl
    exact ⟨hyK,he⟩
  · intro side he
    apply hOff
    exact Or.inr (mem_iUnion_of_mem side ((pEq he) ▸ hR side))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_off_carrier_physical_cases
