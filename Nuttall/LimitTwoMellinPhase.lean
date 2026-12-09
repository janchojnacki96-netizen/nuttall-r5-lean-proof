import Nuttall.LimitTwoJacobiCanonicalTime
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Exact base phase in §11, before doing any asymptotic contour
integration or appealing to Stirling. -/
namespace Nuttall.LimitTwo

open Complex Filter Set

noncomputable def mellinSaddleHeight : ℝ := 8/Real.pi

noncomputable def mellinBaseUpperSaddle : ℂ := (mellinSaddleHeight:ℂ)*Complex.I

/-- After separating the positive real scaling in the logarithm,
the physical x parameter enters the phase linearly. -/
noncomputable def mellinBasePhase (z : ℂ) (x : ℝ) : ℂ :=
  Complex.log z-(z/4)*Complex.log (-z/(mellinSaddleHeight:ℂ))+(z/4)*(1+(x:ℂ))

noncomputable def mellinBasePhaseZ (z : ℂ) (x : ℝ) : ℂ :=
  z⁻¹-Complex.log (-z/(mellinSaddleHeight:ℂ))/4+(x:ℂ)/4

noncomputable def mellinBasePhaseZZ (z : ℂ) : ℂ :=
  -z⁻¹^2-z⁻¹/4

theorem mellinSaddleHeight_pos : 0 < mellinSaddleHeight :=
  div_pos (by norm_num) Real.pi_pos

private theorem scaled_saddle_arg_slit {z : ℂ} (hz : z.im ≠ 0) :
    -z/(mellinSaddleHeight:ℂ) ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.neg_im]
  exact mul_ne_zero (neg_ne_zero.mpr hz) (inv_ne_zero mellinSaddleHeight_pos.ne')

/-- Match the logarithm with the manuscript's literal positive real
denominator (4a_*e^x), where (a_*=2/pi). -/
theorem mellinBasePhase_eq_manuscript {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    mellinBasePhase z x =
      Complex.log z-(z/4)*Complex.log (-z/(((4*(2/Real.pi)*Real.exp x:ℝ)):ℂ))+z/4 := by
  let k := mellinSaddleHeight
  have hk : 0 < k := mellinSaddleHeight_pos
  have hKC : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hE : 0 < Real.exp x := Real.exp_pos x
  have H : (-z/(((4*(2/Real.pi)*Real.exp x:ℝ)):ℂ)) =
      ((Real.exp x)⁻¹:ℝ)*( -z/(k:ℂ)) := by
    change -z/(((4*(2/Real.pi)*Real.exp x:ℝ)):ℂ) =
      (((Real.exp x)⁻¹:ℝ):ℂ)*(-z/(k:ℂ))
    rw [show (4*(2/Real.pi)*Real.exp x:ℝ)=k*Real.exp x by unfold k mellinSaddleHeight; ring]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp
  unfold mellinBasePhase
  rw [H,Complex.log_ofReal_mul (inv_pos.mpr hE) (div_ne_zero (neg_ne_zero.mpr hz) hKC),
    Real.log_inv,Real.log_exp,Complex.ofReal_neg]
  ring

private theorem mellin_scaled_log_hasDerivAt {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun w : ℂ => Complex.log (-w/(mellinSaddleHeight:ℂ))) z⁻¹ z := by
  have hz₀ : z≠0 := fun h => hz (by simp [h])
  have hK : (mellinSaddleHeight:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr mellinSaddleHeight_pos.ne'
  have H := (Complex.hasDerivAt_log (scaled_saddle_arg_slit hz)).comp z
    (((hasDerivAt_id z).neg).div_const (mellinSaddleHeight:ℂ))
  convert H using 1
  all_goals first | rfl | (simp [neg_div,div_eq_mul_inv,mul_inv_rev]; field_simp)

theorem mellinBasePhase_hasDerivAt {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (fun w => mellinBasePhase w x) (mellinBasePhaseZ z x) z := by
  have hZ : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hz)
  have hZ₀ := slitPlane_ne_zero hZ
  have H := Complex.hasDerivAt_log hZ
  have Hd := (hasDerivAt_id z).div_const (4:ℂ)
  have HH := (H.sub (Hd.mul (mellin_scaled_log_hasDerivAt hz))).add
    (Hd.mul_const (1+(x:ℂ)))
  convert HH using 1
  · rfl
  · unfold mellinBasePhaseZ
    simp only [id_eq]
    field_simp
    <;> ring

theorem mellinBasePhaseZ_hasDerivAt {z : ℂ} (hz : z.im≠0) (x : ℝ) :
    HasDerivAt (fun w => mellinBasePhaseZ w x) (mellinBasePhaseZZ z) z := by
  have hZ₀ : z ≠ 0 := fun h => hz (by simp [h])
  have HH := (((hasDerivAt_id z).inv hZ₀).sub
    ((mellin_scaled_log_hasDerivAt hz).div_const (4:ℂ))).add_const ((x:ℂ)/4)
  convert HH using 1
  · rfl
  · simp [mellinBasePhaseZZ,inv_pow,div_eq_mul_inv]

theorem mellinBasePhase_x_hasDerivAt (z : ℂ) (x : ℝ) :
    HasDerivAt (mellinBasePhase z) (z/4) x := by
  have H := (((hasDerivAt_id (x:ℂ)).const_add 1).const_mul (z/4)).const_add
    (Complex.log z-(z/4)*Complex.log (-z/(mellinSaddleHeight:ℂ)))
  convert H.comp_ofReal using 1
  · rfl
  · ring

theorem mellinBaseUpperSaddle_im : mellinBaseUpperSaddle.im = mellinSaddleHeight := by
  simp [mellinBaseUpperSaddle,Complex.mul_im]

theorem mellinBasePhaseZ_at_upperSaddle : mellinBasePhaseZ mellinBaseUpperSaddle 0 = 0 := by
  let k := mellinSaddleHeight
  have hK : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr mellinSaddleHeight_pos.ne'
  have hPi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change ((k:ℂ)*Complex.I)⁻¹-Complex.log (-((k:ℂ)*Complex.I)/(k:ℂ))/4+(0:ℂ)/4=0
  have E : -((k:ℂ)*Complex.I)/(k:ℂ) = -Complex.I := by field_simp
  rw [E,Complex.log_neg_I]
  simp only [mul_inv_rev,Complex.inv_I,zero_div,add_zero]
  unfold k mellinSaddleHeight
  rw [Complex.ofReal_div]
  norm_num
  <;> ring

/-- The exact nondegenerate Hessian at the upper saddle. -/
theorem mellinBasePhaseZZ_at_upperSaddle :
    mellinBasePhaseZZ mellinBaseUpperSaddle =
      (Real.pi:ℂ)^2/64+(Real.pi:ℂ)*Complex.I/32 := by
  unfold mellinBasePhaseZZ mellinBaseUpperSaddle mellinSaddleHeight
  simp only [mul_inv_rev,Complex.inv_I,Complex.ofReal_div,inv_div]
  norm_num
  rw [mul_pow,Complex.I_sq]
  ring

theorem mellinBasePhase_real_on_positive_axis {y : ℝ} (hy : 0<y) :
    (mellinBasePhase ((y:ℂ)*Complex.I) 0).re = Real.log y-Real.pi*y/8 := by
  let k := mellinSaddleHeight
  have hk : 0 < k := mellinSaddleHeight_pos
  have hKC : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have E : -((y:ℂ)*Complex.I)/(k:ℂ) = ((y/k:ℝ):ℂ)*(-Complex.I) := by
    rw [Complex.ofReal_div]
    ring
  unfold mellinBasePhase
  change (Complex.log ((y:ℂ)*Complex.I)-((y:ℂ)*Complex.I/4)*Complex.log (-((y:ℂ)*Complex.I)/(k:ℂ))+
    ((y:ℂ)*Complex.I/4)*(1+((0:ℝ):ℂ))).re = _
  rw [E,Complex.log_ofReal_mul (div_pos hy hk) (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I]
  rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num]
  simp only [div_eq_mul_inv,← Complex.ofReal_inv,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.log_re,mul_zero,zero_mul,zero_sub,mul_one,zero_add,add_zero,one_mul,Complex.one_re,Complex.one_im]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,Complex.norm_I,mul_one]
  simp [Complex.add_im,Complex.mul_im]
  ring


/-- The positive imaginary ray has its strict maximum at the stated
saddle height, not merely a stationary point. -/
theorem mellinBasePhase_real_lt_positive_axis_max {y : ℝ} (hy : 0<y)
    (h : y ≠ mellinSaddleHeight) :
    (mellinBasePhase ((y:ℂ)*Complex.I) 0).re < (mellinBasePhase mellinBaseUpperSaddle 0).re := by
  let k := mellinSaddleHeight
  have hk : 0 < k := mellinSaddleHeight_pos
  change (mellinBasePhase ((y:ℂ)*Complex.I) 0).re <
    (mellinBasePhase ((k:ℂ)*Complex.I) 0).re
  rw [mellinBasePhase_real_on_positive_axis hy,mellinBasePhase_real_on_positive_axis hk]
  have hEdge : y/k ≠ 1 := fun HE => h ((div_eq_iff hk.ne').mp HE |>.trans (one_mul k))
  have H := Real.log_lt_sub_one_of_pos (div_pos hy hk) hEdge
  rw [Real.log_div hy.ne' hk.ne'] at H
  have E : y/k=Real.pi*y/8 := by
    unfold k mellinSaddleHeight
    rw [div_div_eq_mul_div]
    ring
  have F : Real.pi*k/8=1 := by unfold k mellinSaddleHeight; field_simp
  rw [E] at H
  rw [F]
  linarith only [H]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinBasePhase_eq_manuscript
#print axioms Nuttall.LimitTwo.mellinBasePhaseZ_at_upperSaddle
#print axioms Nuttall.LimitTwo.mellinBasePhaseZZ_at_upperSaddle
#print axioms Nuttall.LimitTwo.mellinBasePhase_real_on_positive_axis
#print axioms Nuttall.LimitTwo.mellinBasePhase_real_lt_positive_axis_max
