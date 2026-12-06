import Nuttall.FourierWholeLineShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Nuttall

open Complex

/-- At the integer Fourier frequencies of a period T the complex
exponential has period T, with no numerical trigonometric trust. -/
theorem fourierWitnessPhase_periodic_real {T : ℝ} (hT : T ≠ 0) (k : ℤ) :
    Function.Periodic (fun x : ℝ => fourierWitnessPhase (2*Real.pi*(k:ℝ)/T) (x:ℂ)) T := by
  intro x
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT
  have hE : -(↑(2*Real.pi*(k:ℝ)/T) : ℂ)*I*(T:ℂ) =
      ((-k:ℤ):ℂ)*(2*(Real.pi:ℂ)*I) := by
    push_cast
    field_simp <;> ring
  dsimp only [fourierWitnessPhase]
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,hE,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- At quarter height the ω bound becomes exactly π|k|/(2T).
A cutoff |k|≥N/2 therefore gives πN/(4T). -/
theorem fourier_quarter_height_decay_exponent {T : ℝ} (hT : 0 < T) (k : ℤ) :
    -|2*Real.pi*(k:ℝ)/T|/4 = -Real.pi*|(k:ℝ)|/(2*T) := by
  rw [abs_div,abs_of_nonneg hT.le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*Real.pi)]
  ring

#print axioms fourierWitnessPhase_periodic_real
#print axioms fourier_quarter_height_decay_exponent

end Nuttall
