import Nuttall.DeficitIIFirstModeNativeRayClearance
import Nuttall.DeficitIIFirstModeD9NativeBankMajorant

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Nuttall.DeficitI
noncomputable section

/-- An explicit square-integrable majorant on either literal native
vertical ray. A point one unit to the right of the vertical line is
used for the existing inverse-kernel estimate; it is not a new contour. -/
theorem firstMode_native_ray_reciprocal_majorant
    (G : D10ActualStoppedContour) (tip : Bool) {a C : ℝ} (hC : 0 ≤ C)
    (hTip : (G.E tip).chart.tip.re = a)
    (hOut : (G.E tip).o = if tip then I else -I) :
    let A := firstModeNativeSource G (c61RayIndex G tip)
    let w : ℂ := ((a+1:ℝ):ℂ)
    let g : ℝ → ℝ := fun s => (4*C)*‖(A.point s-w)⁻¹‖
    MemLp g 2 (volume.restrict A.support) ∧
    ∀ s ∈ A.support, ‖w‖ ≤ ‖A.point s‖ →
      0 < ‖A.point s‖ → (2*C)/‖A.point s‖ ≤ g s := by
  intro A w g
  have hw : w.re = a+1 := Complex.ofReal_re _
  have hShift : (1:ℝ) ≤ w.re-a := by rw [hw]; linarith
  have hGap (s : ℝ) (hs : s∈A.support) : 1 ≤ ‖A.point s-w‖ := by
    apply c101_native_ray_closed_source_gap G tip w hTip hOut hShift
    exact subset_closure ⟨s,hs,rfl⟩
  have hLp := A.inverse_memLp w 1 zero_lt_one hGap
  refine ⟨hLp.norm.const_mul (4*C),?_⟩
  intro s hs hFar hPos
  have hg : 0 < ‖A.point s-w‖ := zero_lt_one.trans_le (hGap s hs)
  have he : ‖A.point s-w‖ ≤ 2*‖A.point s‖ := by
    calc
      ‖A.point s-w‖ ≤ ‖A.point s‖+‖w‖ := norm_sub_le _ _
      _ ≤ 2*‖A.point s‖ := by linarith only [hFar]
  change (2*C)/‖A.point s‖ ≤ (4*C)*‖(A.point s-w)⁻¹‖
  rw [norm_inv, ←div_eq_mul_inv]
  calc
    (2*C)/‖A.point s‖ = (4*C)/(2*‖A.point s‖) := by
      field_simp
      <;> ring
    _ ≤ (4*C)/‖A.point s-w‖ :=
      div_le_div_of_nonneg_left (by positivity) hg he

end
end Nuttall.DeficitII
