import Nuttall.DeficitIAnalyticEndpointChart

namespace Nuttall.DeficitI.AnalyticEndpointChart
open Complex
noncomputable section

/-- The horizontal exceptional direction can be recognized by cubing;
no choice of argument interval or angle wrapping is used. -/
theorem endpoint_upper_horizontal_multiplier_balance
    {m : ℂ → ℂ} {B κ v d : ℂ} {b : ℝ}
    (hb : 0 < b) (hB : B^2 = 2*I*(b:ℂ)) (hBr : 0 < B.re)
    (hκ : Complex.exp (-κ) = -1) (hv : v^3 = 1)
    (hR : 0 < (B*m 0).re)
    (hInv : (chartScale (endpointH (2*I*(b:ℂ)) B m) κ 0)^2 * d = 1)
    (hHor : (d*v).im = 0) :
    (m 0).re = -(m 0).im ∧ 0 < (m 0).re := by
  let H := endpointH (2*I*(b:ℂ)) B m
  let S := chartScale H κ 0
  let Q := chartQ H 0
  have hH : H 0 = B * m 0 := by simp [H,endpointH,rootFactor_zero]
  have hQ : Q = B*m 0/2 := (chartQ_zero H).trans (congrArg (fun z => z/2) hH)
  have hQr : 0 < Q.re := by
    rw [hQ,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    exact div_pos hR (by norm_num)
  have hQne : Q ≠ 0 := by
    intro he
    rw [he] at hQr
    exact (lt_irrefl 0) hQr
  have hS : S^3 = -Q := by
    change (Complex.exp ((Complex.log Q-κ)/3))^3 = -Q
    rw [← Complex.exp_nat_mul _ 3,
      show ((3:ℕ):ℂ)*((Complex.log Q-κ)/3) = Complex.log Q+(-κ) by ring,
      Complex.exp_add, Complex.exp_log hQne,hκ]
    ring
  have hLL : (S^2)^3=Q^2 := by
    calc
      (S^2)^3 = (S^3)^2 := by ring
      _ = Q^2 := by rw [hS]; ring
  have hThree : Q^2*(d*v)^3=1 := by
    change S^2*d=1 at hInv
    calc
      Q^2*(d*v)^3 = (S^2*d)^3*v^3 := by rw [← hLL]; ring
      _ = 1 := by rw [hInv,hv]; norm_num
  have hD : d*v = (((d*v).re : ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hHor
  have hDn : (d*v).re ≠ 0 := by
    intro he
    have hzero : d*v=0 := by rw [hD,he,Complex.ofReal_zero]
    simp [hzero] at hThree
  rw [hD,← Complex.ofReal_pow] at hThree
  have hQI : (Q^2).im * (d*v).re^3=0 := by
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,
      mul_zero,zero_add] using congrArg Complex.im hThree
  have hQI' : (Q^2).im=0 := (mul_eq_zero.mp hQI).resolve_right (pow_ne_zero 3 hDn)
  have hQi : Q.im=0 := by
    rw [pow_two,Complex.mul_im] at hQI'
    have hzero : (2*Q.re)*Q.im=0 := by linear_combination hQI'
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hQr.ne')
  have hBreal : B.re^2=B.im^2 := by
    have he := congrArg Complex.re hB
    simp only [pow_two, Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero,zero_add] at he
    nlinarith only [he]
  have hBimag : B.re*B.im=b := by
    have he := congrArg Complex.im hB
    simp only [pow_two, Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero,zero_add,mul_one] at he
    nlinarith only [he]
  have hBi : 0 < B.im := by
    by_contra hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hBr.le (le_of_not_gt hn)
    linarith only [hh,hBimag,hb]
  have hBB : B.im=B.re := by
    have he : (B.im-B.re)*(B.im+B.re)=0 := by linear_combination -hBreal
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos hBi hBr).ne')
  have him0 : B.re*(m 0).im+B.im*(m 0).re=0 := by
    rw [hQ,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.mul_im] at hQi
    linarith only [hQi]
  rw [hBB] at him0
  have he : B.re*((m 0).im+(m 0).re)=0 := by linear_combination him0
  have hh := (mul_eq_zero.mp he).resolve_left hBr.ne'
  have hBal : (m 0).re = -(m 0).im := by linarith only [hh]
  have hBal' : (m 0).im = -(m 0).re := by linarith only [hh]
  rw [Complex.mul_re,hBB,hBal'] at hR
  have hpos : 0 < (m 0).re := by
    by_contra hn
    have hprod := mul_nonpos_of_nonneg_of_nonpos hBr.le (le_of_not_gt hn)
    linarith only [hR,hprod]
  exact ⟨hBal,hpos⟩

end
end Nuttall.DeficitI.AnalyticEndpointChart

#print axioms Nuttall.DeficitI.AnalyticEndpointChart.endpoint_upper_horizontal_multiplier_balance
