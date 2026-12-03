import Nuttall.PointWitnessComplexBound
import Nuttall.PointWitnessComplexReflection
import Nuttall.PointWitnessStripScalar

namespace Nuttall

noncomputable def witnessComplexMoment (t L : ℝ) (s : ℕ) (z : ℂ) : ℂ :=
  phiWitnessComplex ((t:ℂ)+z)*((((L:ℂ)*z)^s)/(s.factorial:ℂ))

private theorem witness_complexMoment_master
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (s : ℕ)
    {z : ℂ} (hz : |z.im| ≤ 1/4) :
    let v := |t+z.re|
    ‖witnessComplexMoment t L s z‖ ≤
      228*Real.exp (v + L*(v+t+1/4) - Real.pi*Real.exp (4*v)/4) := by
  let w := (t:ℂ)+z
  let v := |t+z.re|
  have hwre : w.re = t+z.re := by simp [w,Complex.add_re]
  have hwim : w.im = z.im := by simp [w,Complex.add_im]
  have hφ : ‖phiWitnessComplex w‖ ≤ 228*Real.exp (v-Real.pi*Real.exp (4*v)/4) := by
    rcases le_total 0 w.re with h | h
    · simpa only [v,← hwre,abs_of_nonneg h] using
        norm_phiWitnessComplex_le_right h (by simpa only [hwim] using hz)
    · rw [← phiWitnessComplex_even_on_strip hpar (by simpa only [hwim] using hz)]
      simpa only [v,← hwre,abs_of_nonpos h,Complex.neg_re] using
        norm_phiWitnessComplex_le_right (z:= -w) (by simpa only [Complex.neg_re,neg_nonneg] using h)
          (by simpa only [Complex.neg_im,abs_neg,hwim] using hz)
  have hshift : |z.re| ≤ v+t := by
    have H := abs_add_le (t+z.re) (-t)
    rw [show t+z.re+-t=z.re by ring,abs_neg,abs_of_nonneg ht] at H
    exact H
  have hn : ‖z‖ ≤ v+t+1/4 :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hshift hz)
  have hpow : ‖(((L:ℂ)*z)^s)/(s.factorial:ℂ)‖ ≤ Real.exp (L*(v+t+1/4)) := by
    rw [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL,Complex.norm_natCast]
    calc
      _ ≤ Real.exp (L*‖z‖) := Real.pow_div_factorial_le_exp _ (by positivity) s
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hL)
  dsimp only [witnessComplexMoment]
  rw [norm_mul]
  calc
    _ ≤ (228*Real.exp (v-Real.pi*Real.exp (4*v)/4))*Real.exp (L*(v+t+1/4)) :=
      mul_le_mul hφ hpow (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring

/-- On the compact part of a witness contour the weighted integrand is
bounded by one uniform exponential, independent of the moment index. -/
theorem witness_complexMoment_compact_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (s : ℕ)
    {z : ℂ} (hz : |z.im| ≤ 1/4) (hv : |t+z.re| ≤ 3) :
    ‖witnessComplexMoment t L s z‖ ≤ 228*Real.exp (L*(13/4+t)) := by
  refine (witness_complexMoment_master hpar ht hL s hz).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have h := witness_strip_exponent_nonpos (abs_nonneg (t+z.re))
  have hw := mul_le_mul_of_nonneg_left hv hL
  linarith only [h,hw,show L*(|t+z.re|+t+1/4)=L*|t+z.re|+L*t+L/4 by ring,
    show L*(13/4+t)=3*L+L*t+L/4 by ring]

/-- On the two exterior parts the same integrand has an integrable
envelope decaying exponentially in the absolute translated coordinate. -/
theorem witness_complexMoment_exterior_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hL' : L ≤ 256) (s : ℕ)
    {z : ℂ} (hz : |z.im| ≤ 1/4) (hv : 3 ≤ |t+z.re|) :
    ‖witnessComplexMoment t L s z‖ ≤
      (228*Real.exp (-60000+L*(t+1/4)))*Real.exp (-|t+z.re|) := by
  refine (witness_complexMoment_master hpar ht hL s hz).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have h := witness_strip_tail_exponent hL' hv
  linarith only [h,show L*(|t+z.re|+t+1/4)=L*|t+z.re|+L*(t+1/4) by ring]

#print axioms witness_complexMoment_compact_le
#print axioms witness_complexMoment_exterior_le

end Nuttall
