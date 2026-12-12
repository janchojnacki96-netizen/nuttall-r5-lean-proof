import Nuttall.DeficitIActualRegularAuxiliaryAiryAxisPhysicalAdmission
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot TruncatedDeformation
noncomputable section

/-- The old source inside either strict actual disk consists only
of K and its own outgoing short original vertical piece. Thus the
proved auxiliary finite events give genuine original-source
clearance at a non-event point, including the positive model axis. -/
theorem actual_strict_disk_off_old_source_of_K_and_short_clearance
    (E : Bool→CauchyLensEndpointAssemblyData) {a b : ℝ} {χ : ℝ→ℝ}
    (tip : Bool) {z : ℂ}
    (hTip : (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hOut : (E tip).o=if tip then I else -I)
    (hρb : (E tip).ρ<b) (hDisk : ‖z-(E tip).chart.tip‖<(E tip).ρ)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hK : z∉curvedCut b χ)
    (hV : z∉actualOriginalVerticalDiskPiece E tip) :
    z∉range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq hEnds]
  rintro (hk|hr)
  · exact hK hk
  · apply hV
    have hSide : |z.im-(E tip).chart.tip.im| < (E tip).ρ := by
      rw [←Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans_lt hDisk
    have ha : z.re=a := hr.1
    have hy : z.im≤ -b ∨ b≤z.im := hr.2
    rw [hTip,cartPoint_im] at hSide
    cases tip
    · simp only [Bool.false_eq_true,if_false] at hSide hTip hOut
      have hL : z.im≤ -b := by
        rcases hy with h|h
        · exact h
        · have hh := (abs_lt.mp hSide).2
          linarith only [h,hρb,hh,(E false).ρ_pos]
      have hs : 0≤ -b-z.im := sub_nonneg.mpr hL
      have hR : -b-z.im≤(E false).ρ := by
        have hh := (abs_lt.mp hSide).1
        linarith only [hh]
      refine ⟨-b-z.im,⟨hs,hR⟩,?_⟩
      rw [hTip,hOut]
      apply Complex.ext
      · simp [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,cartPoint_re,ha]
      · simp [Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.neg_im,cartPoint_im]
        <;> ring
    · simp only [if_true] at hSide hTip hOut
      have hU : b≤z.im := by
        rcases hy with h|h
        · have hh := (abs_lt.mp hSide).1
          linarith only [h,hρb,hh,(E true).ρ_pos]
        · exact h
      have hs : 0≤z.im-b := sub_nonneg.mpr hU
      have hR : z.im-b≤(E true).ρ := (abs_lt.mp hSide).2.le
      refine ⟨z.im-b,⟨hs,hR⟩,?_⟩
      rw [hTip,hOut]
      apply Complex.ext
      · simp [Complex.add_re,Complex.mul_re,cartPoint_re,ha]
      · simp [Complex.add_im,Complex.mul_im,cartPoint_im]
        <;> ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_strict_disk_off_old_source_of_K_and_short_clearance
