import Nuttall.PointWitnessFourierDecay
import Nuttall.FourierExactPhase
import Nuttall.FourierPeriodizedL1

namespace Nuttall

open Set Complex MeasureTheory

/-- The Fourier coefficient of the actual scaled-theta moment
periodized over a positive period T, with normalization 1/T. -/
noncomputable def witnessFourierCoefficient (t L T : ℝ) (s : ℕ) (k : ℤ) : ℂ :=
  (∫ x in Ioc (0:ℝ) T,
    (∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ)) *
    fourierWitnessPhase (2*Real.pi*(k:ℝ)/T) (x:ℂ))/(T:ℂ)

/-- Absolute Fourier coefficient bound at arbitrary integer frequency.
This links the whole-line contour calculation to the coefficient of
the periodized function, still before FFT replay or input rounding. -/
theorem norm_witnessFourierCoefficient_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (s : ℕ) (k : ℤ) :
    ‖witnessFourierCoefficient t L T s k‖ ≤
      ((6840*Real.exp (L*(13/4)))*Real.exp (-Real.pi*|(k:ℝ)|/(2*T)))/T := by
  let f (x : ℝ) := witnessComplexMoment t L s (x:ℂ)
  let ω := 2*Real.pi*(k:ℝ)/T
  let w (x : ℝ) := fourierWitnessPhase ω (x:ℂ)
  have hf : Integrable f := by
    simpa [f] using (witness_complexMoment_line_L1 hpar ht ht' hL hL' htL
      (y:=0) (by norm_num) s).1
  have hw : Continuous w := by dsimp [w,fourierWitnessPhase]; fun_prop
  have hnorm (x : ℝ) : ‖w x‖ = 1 := by
    dsimp [w]
    rw [norm_fourierWitnessPhase,Complex.ofReal_im,mul_zero,Real.exp_zero]
  have hfw : Integrable (fun x => f x*w x) :=
    hf.norm.mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by rw [norm_mul,hnorm,mul_one])
  have he := integral_periodization_mul_periodic_of_integrable f w hT
    (fourierWitnessPhase_periodic_real hT.ne' k) hfw
  change ‖(∫ x in Ioc (0:ℝ) T, (∑' n : ℤ, f (x+(n:ℝ)*T))*w x)/(T:ℂ)‖ ≤ _
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hT.le]
  apply div_le_div_of_nonneg_right _ hT.le
  rw [← fourier_quarter_height_decay_exponent hT k]
  exact norm_witness_fourier_transform_le hpar ht ht' hL hL' htL s ω

#print axioms norm_witnessFourierCoefficient_le

end Nuttall
