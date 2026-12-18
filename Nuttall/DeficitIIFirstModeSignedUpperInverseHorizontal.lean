import Nuttall.DeficitIIFirstModeUpperMultiplierAngleGap
import Nuttall.DeficitIISignedGluedCutReflection
import Nuttall.DeficitIPhysicalChartOutwardAxis

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI PhaseGraphSlope EndpointPositivity AnalyticEndpointChart
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- A principal upper inverse center direction has at least half
its speed inward horizontally when the multiplier is right and below. -/
theorem firstMode_upper_inverse_center_horizontal_of_Q
    {Q : ℂ} (hRe : 0 < Q.re) (hIm : Q.im ≤ 0) :
    let V := (Complex.exp ((Complex.log Q-(Real.pi:ℂ)*I)/3)^2)⁻¹
    ‖V‖/2 ≤ (-V).re := by
  intro V
  let w := (2/3:ℂ)*((Real.pi:ℂ)*I-Complex.log Q)
  have he : V = Complex.exp w := by
    unfold V w
    rw [← Complex.exp_nat_mul _ 2, ← Complex.exp_neg]
    congr 1
    ring
  have ha : -Real.pi/2 ≤ Complex.arg Q := by
    have hh := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hRe.le)).1
    linarith only [hh]
  have hb : Complex.arg Q ≤ 0 := by
    rcases hIm.eq_or_lt with h | h
    · exact (Complex.arg_eq_zero_iff.mpr ⟨hRe.le,h⟩).le
    · exact (Complex.arg_neg_iff.mpr h).le
  have hwim : w.im=(2/3:ℝ)*(Real.pi-Complex.arg Q) := by
    unfold w
    rw [show (2/3:ℂ) = ((2/3:ℝ):ℂ) by push_cast; rfl]
    simp [Complex.mul_im,Complex.mul_re,Complex.sub_im,Complex.log_im]
  have hLo : 2*Real.pi/3 ≤ w.im := by rw [hwim]; linarith only [hb]
  have hHi : w.im ≤ Real.pi := by rw [hwim]; linarith only [ha]
  have hCos : Real.cos w.im ≤ -(1/2:ℝ) := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0≤2*Real.pi/3 by positivity) hHi hLo
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three] at hh
    exact hh
  rw [he,Complex.norm_exp,Complex.neg_re,Complex.exp_re]
  linarith only [mul_le_mul_of_nonneg_left hCos (Real.exp_pos w.re).le]

/-- At the actual signed upper saddle, the inverse chart has a uniform
half-speed horizontal component toward the left. -/
theorem firstMode_signed_upper_inverse_center_horizontal
    {e lam r s dlo dhi K : ℝ} (S : TempoA16Saddle e lam)
    (he : 0 ≤ e) (hSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (D : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) r s dlo dhi K) :
    ‖D.Z₁ 0‖/2 ≤ (-D.Z₁ 0).re := by
  let H := d66H S 1
  let M := phaseM S.u S.h S.R e (endpointPoint S.a S.b 1)
  have he1 : e≤1 := by linarith only [hSmall]
  have hInput := a19_signed_endpoint_input S he he1 hbudget (Or.inl (rfl : (1:ℝ)=1))
  have hH0 : 0<(H 0).re := (show (0:ℝ)<2/27 by norm_num).trans_le hInput.2.2.2.2
  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic (hInput.1 0 (Metric.mem_ball_self (by norm_num)))
  have hHi : (H 0).im ≤ 0 := by
    change (endpointH _ (endpointFactor S.b 1)
      (fun ξ => phaseM S.u S.h S.R e (endpointPoint S.a S.b 1+ξ)) 0).im ≤ 0
    simp only [endpointH,rootFactor_zero,add_zero,one_mul]
    change (endpointFactor S.b 1 * M).im ≤ 0
    have hGap : M.re < -M.im := firstMode_upper_multiplier_angle_gap S he hSmall hbudget
    have hSum : M.re + M.im ≤ 0 := by linarith only [hGap]
    have hc : 0≤Real.sqrt S.b := Real.sqrt_nonneg _
    have hProd := mul_nonpos_of_nonneg_of_nonpos hc hSum
    have hEq : (endpointFactor S.b 1 * M).im = Real.sqrt S.b * (M.re+M.im) := by
      simp [endpointFactor,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.mul_re] <;> ring
    rw [hEq]
    exact hProd
  have hQRe : 0<(chartQ H 0).re := by
    rw [chartQ_zero,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    exact div_pos hH0 (by norm_num)
  have hQIm : (chartQ H 0).im≤0 := by
    rw [chartQ_zero,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
    exact div_nonpos_of_nonpos_of_nonneg hHi (by norm_num)
  obtain ⟨_,_,hd,_⟩ := endpoint_chart_local ((Real.pi:ℂ)*I) hHa hH0
  have hChart : d66Chart S 1 = chartL H ((Real.pi:ℂ)*I) := by
    change chartL H (((1:ℝ):ℂ)*(Real.pi:ℂ)*I) = _
    simp only [Complex.ofReal_one,one_mul]
  rw [D.centerDerivative,hChart,hd.deriv]
  exact firstMode_upper_inverse_center_horizontal_of_Q hQRe hQIm

end
end Nuttall.DeficitII
