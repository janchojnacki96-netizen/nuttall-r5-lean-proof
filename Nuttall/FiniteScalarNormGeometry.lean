import Nuttall.FiniteScalarScore
import Nuttall.ShiftCoreScaling

namespace Nuttall

theorem scalarScale_sq_eq {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    shiftScale d^2 = (1-d)/(1+d) := by
  unfold shiftScale
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hd₁) (by linarith))

theorem scalarCosineProduct_sq_eq {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    (shiftCosine d*d)^2 = d^2*(1-d^2) := by
  unfold shiftCosine
  rw [mul_pow, Real.sq_sqrt (by nlinarith only [sq_nonneg d, mul_nonneg hd (sub_nonneg.mpr hd₁), hd₁])]
  ring

/-- The parity-geometric denominator is bounded by the left endpoint
of a positive norm-table bin. -/
theorem scalarNormBin_parity_denominator {x d : ℝ} (hx : 0 < x) (hxd : x ≤ d)
    (hd₁ : d ≤ 1) : 1/(1-shiftScale d^4) ≤ (1+x)^2/(4*x) := by
  have hd : 0 < d := hx.trans_le hxd
  have hp : 0 < 1+d := by linarith
  have hscale : shiftScale d^4 = ((1-d)/(1+d))^2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, scalarScale_sq_eq hd.le hd₁]
  rw [hscale, show 1-((1-d)/(1+d))^2 = (4*d)/(1+d)^2 by field_simp; ring,
    one_div_div]
  have hx₁ : x ≤ 1 := hxd.trans hd₁
  have hprod : 0 ≤ (d-x)*(1-d*x) := by
    apply mul_nonneg (sub_nonneg.mpr hxd)
    have h : d*x ≤ 1 := (mul_le_mul_of_nonneg_right hd₁ hx.le).trans (by simpa using hx₁)
    linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hprod]

/-- The diagonal-retaining squared correction majorant decreases over
a positive norm-table bin. -/
theorem scalarNormBin_correction_sq {x d : ℝ} (hx : 0 < x) (hxd : x ≤ d) (hd₁ : d ≤ 1) :
    let s := shiftScale d
    (1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2 ≤
      (1-x)^2*(1+x)/(8*x)+(1-x)*(1+x)/(4*x^2) := by
  have hd : 0 < d := hx.trans_le hxd
  have hp : 0 < 1+d := by linarith
  have hd2 : 0 ≤ 1-d^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁) hp.le]
  have hx₁ : x ≤ 1 := hxd.trans hd₁
  have hx2 : 0 ≤ 1-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁) (show 0 ≤ 1+x by linarith)]
  have hsq : x^2 ≤ d^2 := pow_le_pow_left₀ hx.le hxd _
  have hnum₁ : (1-d)*(1-d^2) ≤ (1-x)*(1-x^2) :=
    mul_le_mul (by linarith) (by linarith) hd2 (by linarith)
  have h₁ : (1-d)*(1-d^2)/(8*d) ≤ (1-x)*(1-x^2)/(8*x) :=
    (div_le_div_of_nonneg_right hnum₁ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have h₂ : (1-d^2)/(4*d^2) ≤ (1-x^2)/(4*x^2) :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
      (div_le_div_of_nonneg_left hx2 (by positivity) (by linarith))
  dsimp only
  rw [scalarScale_sq_eq hd.le hd₁,
    show 1-(1-d)/(1+d) = 2*d/(1+d) by field_simp; ring]
  calc
    _ = (1-d)*(1-d^2)/(8*d)+(1-d^2)/(4*d^2) := by field_simp [hd.ne',hp.ne']; ring
    _ ≤ (1-x)*(1-x^2)/(8*x)+(1-x^2)/(4*x^2) := add_le_add h₁ h₂
    _ = _ := by ring

/-- A checked integer inequality certifies the power of a dyadic bound,
independently of the procedure used to round the power. -/
theorem scalarNormBin_power_of_check {D x Y n : ℕ} {s : ℝ} (hD : 0 < D)
    (hs : 0 ≤ s) (hx : s ≤ (x:ℝ)/(D:ℝ))
    (hcheck : x^n*D ≤ Y*D^n) :
    s^n ≤ (Y:ℝ)/(D:ℝ) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hh : (x:ℝ)^n*(D:ℝ) ≤ (Y:ℝ)*(D:ℝ)^n := by exact_mod_cast hcheck
  apply (pow_le_pow_left₀ hs hx n).trans
  rw [div_pow]
  exact (div_le_div_iff₀ (pow_pos hD' _) hD').2 hh

#print axioms scalarNormBin_parity_denominator
#print axioms scalarNormBin_correction_sq
#print axioms scalarNormBin_power_of_check

end Nuttall
