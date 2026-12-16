import Nuttall.DeficitIIFirstModeEndpointClearanceByHeight

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section

/-- Only the transverse width is charged to the remaining inward
height, not the entire norm of the bank point. -/
theorem firstMode_endpoint_before_axis_of_transverse_width
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ)
    (l : ℂ) (hl : l ∈ closedBall (0:ℂ) Q.S) (hre : l.re ≤ 0)
    (hMargin : Q.V*|(l.im)| < Q.my*(Q.S+l.re)) :
    (-σ)*(Z l).im < (-σ)*(Z (-(Q.S:ℂ))).im := by
  have hNorm : ‖l‖≤Q.S := by simpa only [mem_closedBall,dist_zero_right] using hl
  have ht : -l.re ∈ Icc 0 Q.S := by
    refine ⟨neg_nonneg.mpr hre,?_⟩
    rw [←abs_of_nonpos hre]
    exact (Complex.abs_re_le_norm l).trans hNorm
  have ha : (l.re:ℂ) ∈ closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hre] using ht.2
  have hsplit : l-(l.re:ℂ)=(l.im:ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hDist := C.distortion (l.re:ℂ) ha l hl
  rw [hsplit,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hDist
  have hI := (Complex.abs_im_le_norm (Z l-Z (l.re:ℂ))).trans hDist
  rw [Complex.sub_im] at hI
  have hAxis := firstMode_signed_axis_remaining_height C ht
  simp only [sub_neg_eq_add,Complex.ofReal_neg,neg_neg] at hAxis
  rcases C.sign with hh|hh
  · rw [hh] at hAxis ⊢
    linarith only [hAxis,hMargin,(abs_le.mp hI).1]
  · rw [hh] at hAxis ⊢
    linarith only [hAxis,hMargin,(abs_le.mp hI).2]

end
end Nuttall.DeficitII
