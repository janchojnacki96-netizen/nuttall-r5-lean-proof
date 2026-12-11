import Nuttall.DeficitIPhysicalTipFullSlitSupport
import Nuttall.DeficitIPhysicalMomentContour
import Nuttall.DeficitICurvedRoot
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.AnalyticEndpointChart
noncomputable section

/-- Off the cut, a negative-real-part model point on an actual upper
endpoint chart cannot meet the original Cauchy source. The near
vertical upper tail is in the chart right half-plane; the opposite
tail is ruled out by the physical distance less than 2b. -/
theorem physical_upper_oblique_off_original_source
    {a b r s dlo dhi K : ℝ} {H : ℂ → ℂ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hends : χ (-b) = a ∧ χ b = a)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b)
      (chartL H ((Real.pi:ℂ)*I)) r s dlo dhi K)
    (hQ : ∀ ξ ∈ closedBall (0:ℂ) r, 0 < (chartQ H ξ).re)
    {l : ℂ} (hl : l ∈ closedBall (0:ℂ) s) (hLeft : l.re < 0)
    (hDist : ‖D.Z l-cartPoint a b‖ < 2*b)
    (hOff : D.Z l ∉ curvedCut b χ) :
    D.Z l ∉ range (physicalMomentPoint a b χ) := by
  rintro ⟨y,hy⟩
  by_cases hInt : y ∈ Ioo (-b) b
  · have H' : cartPoint (χ y) y ∈ curvedCut b χ := by
      change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
        (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
      simp only [cartPoint_im,cartPoint_re]
      exact ⟨⟨hInt.1.le,hInt.2.le⟩,True.intro⟩
    have hZ : D.Z l = cartPoint (χ y) y := by
      simpa only [physicalMomentPoint,if_pos hInt] using hy.symm
    exact hOff (by rw [hZ]; exact H')
  have hZ : D.Z l = cartPoint a y := by
    simpa only [physicalMomentPoint,if_neg hInt] using hy.symm
  by_cases hsmall : y ≤ -b
  · have hn : |y-b| ≤ ‖D.Z l-cartPoint a b‖ := by
      rw [hZ]
      simpa only [Complex.sub_im,cartPoint_im] using
        Complex.abs_im_le_norm (cartPoint a y-cartPoint a b)
    rw [abs_of_nonpos (by linarith only [hsmall,hb] : y-b≤0)] at hn
    linarith only [hsmall,hn,hDist]
  have hlarge : b ≤ y := by
    by_contra! hyb
    exact hInt ⟨lt_of_not_ge hsmall,hyb⟩
  rcases hlarge.eq_or_lt with hyb | hyb
  · have H' : cartPoint a b ∈ curvedCut b χ := by
      change (cartPoint a b).im ∈ Icc (-b) b ∧
        (cartPoint a b).re = χ (cartPoint a b).im
      simp only [cartPoint_im,cartPoint_re]
      exact ⟨⟨by linarith only [hb],le_rfl⟩,hends.2.symm⟩
    exact hOff (by rw [hZ,← hyb]; exact H')
  · let t := y-b
    have ht : 0 < t := sub_pos.mpr hyb
    have hξ : D.Z l-cartPoint a b = I*(t:ℂ) := by
      rw [hZ]
      unfold cartPoint t
      push_cast
      ring
    have hw := (D.right l hl).1
    have hx : I*(t:ℂ) ∈ closedBall (0:ℂ) r := by
      rw [← hξ, mem_closedBall,dist_zero_right,← dist_eq_norm]
      exact (mem_ball.mp hw).le
    have hp := physical_upper_chart_vertical_re_pos ht (hQ _ hx)
    have hchart := (D.right l hl).2
    rw [hξ] at hchart
    rw [hchart] at hp
    exact lt_asymm hp hLeft

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_off_original_source
