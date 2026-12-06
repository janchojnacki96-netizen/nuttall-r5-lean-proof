import Nuttall.FourierExactPhase
import Mathlib.Analysis.Fourier.AddCircle

namespace Nuttall

open Set Complex MeasureTheory

/-- Coefficients using the manuscript's negative Fourier phase and
unit normalization for any positive period. -/
noncomputable def witnessPeriodicIntegralCoeff (T : ℝ) (g : ℝ → ℂ) (k : ℤ) : ℂ :=
  (∫ x in Ioc (0:ℝ) T, g x*fourierWitnessPhase (2*Real.pi*(k:ℝ)/T) (x:ℂ))/(T:ℂ)

private theorem addCircle_fourier_eq_positive_phase {T : ℝ} (k : ℤ) (x : ℝ) :
    fourier k (x:AddCircle T) = fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) (x:ℂ) := by
  rw [fourier_coe_apply,fourierWitnessPhase]
  congr 1
  push_cast
  ring

/-- Recover a continuous periodic function pointwise from its regular
Fourier coefficients once their absolute geometric bound gives
summability. This is the identity needed at the actual FFT nodes. -/
theorem hasSum_witnessPeriodicFourierSeries (g : ℝ → ℂ) {T : ℝ}
    (hT : 0 < T) (hg : Continuous g) (hp : Function.Periodic g T)
    (hc : Summable (witnessPeriodicIntegralCoeff T g)) (x : ℝ) :
    HasSum (fun k : ℤ => witnessPeriodicIntegralCoeff T g k *
      fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) (x:ℂ)) (g x) := by
  let : Fact (0 < T) := ⟨hT⟩
  let G : C(AddCircle T, ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr (by
    change Continuous (fun x : ℝ => hp.lift (x:AddCircle T))
    simpa only [Function.Periodic.lift_coe] using hg)⟩
  have he (k : ℤ) : fourierCoeff G k = witnessPeriodicIntegralCoeff T g k := by
    rw [fourierCoeff_eq_intervalIntegral _ k 0,zero_add,intervalIntegral.integral_of_le hT.le]
    unfold witnessPeriodicIntegralCoeff
    have H :
        (∫ x in Ioc (0:ℝ) T, fourier (-k) (x:AddCircle T) • G (x:AddCircle T)) =
          ∫ x in Ioc (0:ℝ) T, g x * fourierWitnessPhase (2*Real.pi*(k:ℝ)/T) (x:ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      change fourier (-k) (x:AddCircle T) • hp.lift (x:AddCircle T) = _
      rw [Function.Periodic.lift_coe,smul_eq_mul,addCircle_fourier_eq_positive_phase]
      rw [show -(2*Real.pi*((-k:ℤ):ℝ)/T) = 2*Real.pi*(k:ℝ)/T by push_cast; ring,mul_comm]
    rw [H,one_div,Complex.real_smul,Complex.ofReal_inv]
    simp only [div_eq_mul_inv,mul_comm]
  have heq : fourierCoeff G = witnessPeriodicIntegralCoeff T g := funext he
  have hs : Summable (fourierCoeff G) := heq ▸ hc
  have H := has_pointwise_sum_fourier_series_of_summable hs (x:AddCircle T)
  simp only [heq,smul_eq_mul,addCircle_fourier_eq_positive_phase] at H
  exact H

#print axioms hasSum_witnessPeriodicFourierSeries

end Nuttall
