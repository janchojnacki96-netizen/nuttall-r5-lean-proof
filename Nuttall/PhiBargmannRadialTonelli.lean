import Nuttall.PhiBargmannRadialMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FunProp

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def bargmannRadialWeight (n : ℕ) (r : ℝ) : ℝ :=
  (2*r)*((r^2)^n*Real.exp (-(r^2)))

theorem bargmannRadialWeight_measurable (n : ℕ) : Measurable (bargmannRadialWeight n) := by
  unfold bargmannRadialWeight
  fun_prop

theorem bargmannRadialWeight_integrable (n : ℕ) :
    IntegrableOn (bargmannRadialWeight n) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_sq
    (b:=1) (by norm_num) (s := ((2*n+1:ℕ):ℝ)) (by exact_mod_cast (show (-1:ℤ) < (↑(2*n+1:ℕ):ℤ) by omega))
  have E : bargmannRadialWeight n = fun r : ℝ =>
      2 * (r^((2*n+1:ℕ):ℝ)*Real.exp (-(1:ℝ)*r^2)) := by
    funext r
    have hp : r^(2*n+1) = ((r^2)^n)*r := by rw [pow_succ,pow_mul]
    rw [bargmannRadialWeight,Real.rpow_natCast,hp,neg_one_mul]
    ring
  rw [E]
  exact H.const_mul 2

/-- The nonnegative version of the radial moment supplies the same
factorial in the Tonelli integral. -/
theorem bargmann_radial_factorial_lintegral (n : ℕ) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (bargmannRadialWeight n r)) =
      (n.factorial:ℝ≥0∞) := by
  have hn : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ bargmannRadialWeight n r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 ≤ r := hr.le
    unfold bargmannRadialWeight
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (bargmannRadialWeight_integrable n) hn]
  exact (congrArg ENNReal.ofReal (bargmann_radial_factorial n)).trans (by simp)

theorem bargmann_radial_two_factorials_lintegral (i j : ℕ) (a : ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi 0, ∫⁻ s : ℝ in Ioi 0,
      (a * ENNReal.ofReal (bargmannRadialWeight i r)) *
        ENNReal.ofReal (bargmannRadialWeight j s)) =
      (a * (i.factorial:ℝ≥0∞)) * (j.factorial:ℝ≥0∞) := by
  have hm (n : ℕ) : Measurable (fun r => ENNReal.ofReal (bargmannRadialWeight n r)) :=
    ENNReal.measurable_ofReal.comp (bargmannRadialWeight_measurable n)
  have inner (r : ℝ) :
      (∫⁻ s : ℝ in Ioi 0, (a * ENNReal.ofReal (bargmannRadialWeight i r)) *
        ENNReal.ofReal (bargmannRadialWeight j s)) =
      (a * ENNReal.ofReal (bargmannRadialWeight i r)) * (j.factorial:ℝ≥0∞) := by
    rw [lintegral_const_mul _ (hm j),bargmann_radial_factorial_lintegral]
  simp_rw [inner]
  calc
    _ = ∫⁻ r : ℝ in Ioi 0, (a * (j.factorial:ℝ≥0∞)) *
      ENNReal.ofReal (bargmannRadialWeight i r) := by
        apply lintegral_congr
        intro r
        ac_rfl
    _ = _ := by
      rw [lintegral_const_mul _ (hm i),bargmann_radial_factorial_lintegral]
      ac_rfl

#print axioms bargmann_radial_two_factorials_lintegral

end
end Nuttall
