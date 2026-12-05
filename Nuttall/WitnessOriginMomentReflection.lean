import Nuttall.PointWitnessPositiveActualIntegral
import Nuttall.WitnessOriginPeriodizedParity
import Mathlib.Algebra.Ring.Parity

namespace Nuttall

/-- At the origin, the parity of the real-axis moment is the parity
of its monomial, since the theta kernel is even. -/
theorem witnessOriginMoment_reflect (h_even : Function.Even W5.Phi)
    (L u : ℝ) (s : ℕ) :
    witnessComplexMoment 0 L s ((-u:ℝ):ℂ) =
       if s%2=0 then witnessComplexMoment 0 L s (u:ℂ)
       else -witnessComplexMoment 0 L s (u:ℂ) := by
  simp only [witnessComplexMoment_ofReal, zero_add, h_even u, mul_neg]
  rw [neg_pow, neg_one_pow_eq_pow_mod_two]
  by_cases hs : s%2=0
  · simp [hs]
  · have hs' : s%2=1 := by omega
    simp [hs', neg_div]

/-- Reflection of sampled values over one period, after taking their
real parts. -/
theorem witnessOriginMoment_periodized_re_reflect (h_even : Function.Even W5.Phi)
    (L T x : ℝ) (s : ℕ) :
    (∑' n : ℤ, witnessComplexMoment 0 L s (((T-x)+(n:ℝ)*T:ℝ):ℂ)).re =
      if s%2=0 then
        (∑' n : ℤ, witnessComplexMoment 0 L s ((x+(n:ℝ)*T:ℝ):ℂ)).re
      else -(∑' n : ℤ, witnessComplexMoment 0 L s ((x+(n:ℝ)*T:ℝ):ℂ)).re := by
  have H := witnessPeriodization_reflect
    (fun u : ℝ => witnessComplexMoment 0 L s (u:ℂ)) T s
    (witnessOriginMoment_reflect h_even L · s) x
  have H' := congrArg Complex.re H
  by_cases hs : s%2=0 <;> simpa [hs] using H'

#print axioms witnessOriginMoment_reflect
#print axioms witnessOriginMoment_periodized_re_reflect

end Nuttall
