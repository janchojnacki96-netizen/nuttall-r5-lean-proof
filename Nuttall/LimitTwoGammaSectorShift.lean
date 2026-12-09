import Nuttall.LimitTwoGammaSectorDeriv

/-! Shifted sector Stirling with the correct branch at a positive real
translation, to isolate the actual phase at (5-a*z)/4 from the fixed
offset 5/4 in the Gamma argument. -/
namespace Nuttall.LimitTwo

open Complex

private theorem sector_translate_re {w : ℂ} {η s : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hw : (2*η-1)*‖w‖≤w.re) (hs : 0≤s) :
    (2*η-1)*‖w+(s:ℂ)‖ ≤ (w+(s:ℂ)).re := by
  have Hplus : ‖w+(s:ℂ)‖ ≤ ‖w‖+s := by
    simpa [abs_of_nonneg hs] using norm_add_le w (s:ℂ)
  have Hminus : ‖w‖-s ≤ ‖w+(s:ℂ)‖ := by
    have H := norm_add_le (w+(s:ℂ)) (-(s:ℂ))
    rw [add_neg_cancel_right,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at H
    linarith
  rw [Complex.add_re,Complex.ofReal_re]
  by_cases h : 0 ≤ 2*η-1
  · have H := mul_le_mul_of_nonneg_left Hplus h
    nlinarith only [hw,H,mul_nonneg (sub_nonneg.mpr hη₁) hs]
  · have H := mul_le_mul_of_nonpos_left Hminus (le_of_not_ge h)
    nlinarith only [hw,H,mul_nonneg hη hs]

/-- Exact branch-safe logarithm splitting for a positive real shift in
the same slit domain. -/
theorem log_pos_translate_eq_log_add {w : ℂ} {s : ℝ} (hw : w∈slitPlane)
    (hws : w+(s:ℂ)∈slitPlane) :
    Complex.log (w+(s:ℂ)) = Complex.log w + Complex.log (1+(s:ℂ)/w) := by
  let z := w+(s:ℂ)
  have HargZ : Complex.arg z < Real.pi := by
    rcases mem_slitPlane_iff.mp hws with h | h
    · exact Complex.arg_lt_pi_iff.mpr (Or.inl h.le)
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr h)
  have HargW : Complex.arg w < Real.pi := by
    rcases mem_slitPlane_iff.mp hw with h | h
    · exact Complex.arg_lt_pi_iff.mpr (Or.inl h.le)
    · exact Complex.arg_lt_pi_iff.mpr (Or.inr h)
  have hI : z.im=w.im := by simp [z,Complex.add_im]
  let A := Complex.log z-Complex.log w
  have Hlo : -Real.pi < A.im := by
    unfold A
    rw [Complex.sub_im,Complex.log_im,Complex.log_im]
    by_cases h : 0≤w.im
    · have hz := Complex.arg_nonneg_iff.mpr (show 0≤z.im by rwa [hI])
      linarith only [hz,HargW]
    · have hz := Complex.arg_neg_iff.mpr (lt_of_not_ge h)
      linarith only [hz,Complex.neg_pi_lt_arg z]
  have Hhi : A.im ≤ Real.pi := by
    unfold A
    rw [Complex.sub_im,Complex.log_im,Complex.log_im]
    by_cases h : 0≤w.im
    · have hw := Complex.arg_nonneg_iff.mpr h
      linarith only [hw,HargZ]
    · have hz := Complex.arg_neg_iff.mpr (show z.im<0 by rw [hI]; exact lt_of_not_ge h)
      linarith only [hz,Complex.neg_pi_lt_arg w]
  have E : Complex.exp A=1+(s:ℂ)/w := by
    unfold A z
    rw [Complex.exp_sub,Complex.exp_log (slitPlane_ne_zero hws),Complex.exp_log (slitPlane_ne_zero hw)]
    rw [add_div,div_self (slitPlane_ne_zero hw)]
  have HA := Complex.log_exp Hlo Hhi
  rw [E] at HA
  change Complex.log z=_
  rw [HA]
  unfold A
  ring

noncomputable def gammaSectorStirlingShiftRemainder (w : ℂ) (s : ℝ) : ℂ :=
  (w+(s:ℂ)-1/2)*Complex.log (1+(s:ℂ)/w)-(s:ℂ)+gammaSectorStirlingRemainder (w+(s:ℂ))

/-- Actual shifted complex Stirling formula, retaining the fixed
offset in the power of w, and controlling the new remainder uniformly. -/
theorem Gamma_pos_shift_eq_sectorStirling {w : ℂ} {η s : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re)
    (hW : w≠0) (hs : 0≤s) (hr : max 1 (2*s) ≤ ‖w‖) :
    Complex.Gamma (w+(s:ℂ)) = (Real.sqrt (2*Real.pi):ℂ)*
      Complex.exp ((w+(s:ℂ)-1/2)*Complex.log w-w+gammaSectorStirlingShiftRemainder w s) ∧
    ‖gammaSectorStirlingShiftRemainder w s‖ ≤
      ((s+2)*s^2+s*(s+1/2)+1/(4*η))/‖w‖ := by
  let r := ‖w‖
  let z := w+(s:ℂ)
  let v := (s:ℂ)/w
  have hr₁ : 1≤r := (le_max_left ..).trans hr
  have hrs : 2*s≤r := (le_max_right ..).trans hr
  have hR : 0<r := zero_lt_one.trans_le hr₁
  have hA : w∈slitPlane := by
    simpa using translated_slit_of_sector (u:=(0:ℝ)) hη hη₁ hw hW le_rfl
  have hZ : z∈slitPlane := translated_slit_of_sector hη hη₁ hw hW hs
  have hRZ : r/2≤‖z‖ := by
    have H := norm_add_le z (-(s:ℂ))
    rw [show z+ -(s:ℂ)=w by unfold z; ring,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hs] at H
    change r ≤ ‖z‖+s at H
    linarith only [H,hrs]
  obtain ⟨HG,HE⟩ := Gamma_eq_sectorStirling hη hη₁
    (sector_translate_re hη.le hη₁ hw hs) (slitPlane_ne_zero hZ)
  refine ⟨?_,?_⟩
  · rw [HG,log_pos_translate_eq_log_add hA hZ]
    congr 2
    unfold gammaSectorStirlingShiftRemainder
    ring
  have hvN : ‖v‖=s/r := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  have hv : ‖v‖≤1/2 := by
    rw [hvN]
    exact (div_le_iff₀ hR).mpr (by linarith only [hrs])
  have hL : ‖Complex.log (1+v)-v‖ ≤ (s/r)^2 := by
    have H := Complex.norm_log_one_add_sub_self_le (hv.trans_lt (by norm_num))
    have HI : (1-‖v‖)⁻¹≤2 := by
      rw [← one_div,div_le_iff₀ (by linarith only [hv])]
      linarith only [hv]
    rw [← hvN]
    exact H.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left HI (sq_nonneg _)) (by norm_num)).trans_eq (by ring))
  have hProd : ‖z-1/2‖≤(s+2)*r := calc
    _ ≤ ‖z‖+‖(1/2:ℂ)‖ := norm_sub_le _ _
    _ ≤ r+s+1/2 := by
      have H : ‖z‖≤r+s := by simpa [z,r,abs_of_nonneg hs] using norm_add_le w (s:ℂ)
      norm_num
      linarith only [H]
    _ ≤ _ := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hr₁),hr₁]
  have hOff : ‖(s:ℂ)-1/2‖≤s+1/2 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] using norm_sub_le (s:ℂ) (1/2:ℂ)
  have hAlgebra : (z-1/2)*Complex.log (1+v)-(s:ℂ) =
      (z-1/2)*(Complex.log (1+v)-v)+((s:ℂ)-1/2)*v := by
    unfold z v
    field_simp
    ring
  have hErr : ‖gammaSectorStirlingRemainder z‖ ≤ (1/(4*η))/r := by
    refine HE.trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by positivity) (half_pos hR) hRZ).trans_eq (by ring)
  change ‖(z-1/2)*Complex.log (1+v)-(s:ℂ)+gammaSectorStirlingRemainder z‖ ≤ _
  rw [hAlgebra]
  apply (norm_add_le ((z-1/2)*(Complex.log (1+v)-v)+((s:ℂ)-1/2)*v)
    (gammaSectorStirlingRemainder z)).trans
  calc
    _ ≤ (‖(z-1/2)*(Complex.log (1+v)-v)‖+‖((s:ℂ)-1/2)*v‖)+‖gammaSectorStirlingRemainder z‖ := by
      exact add_le_add_left (norm_add_le ((z-1/2)*(Complex.log (1+v)-v)) (((s:ℂ)-1/2)*v))
        ‖gammaSectorStirlingRemainder z‖
    _ ≤ ((s+2)*r*(s/r)^2+(s+1/2)*(s/r))+(1/(4*η))/r := by
      rw [norm_mul,norm_mul,hvN]
      exact add_le_add
        (add_le_add (mul_le_mul hProd hL (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hOff (by positivity))) hErr
    _ = _ := by field_simp; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.log_pos_translate_eq_log_add
#print axioms Nuttall.LimitTwo.Gamma_pos_shift_eq_sectorStirling
