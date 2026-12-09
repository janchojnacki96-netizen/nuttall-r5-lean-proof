import Nuttall.PointWitnessComplexActual
import Nuttall.PointWitnessComplexMomentEnvelope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Nuttall

open MeasureTheory Set

theorem witnessComplexMoment_ofReal (t L u : ℝ) (s : ℕ) :
    witnessComplexMoment t L s (u:ℂ) =
      ((W5.Phi (t+u)*((L*u)^s/(s.factorial:ℝ)):ℝ):ℂ) := by
  rw [witnessComplexMoment,← Complex.ofReal_add,phiWitnessComplex_ofReal]
  push_cast <;> rfl

/-- The real part of the analytic half-line integral is exactly the
positive moment used by the witness input formula. Changing the
origin from open to closed does not affect the Lebesgue integral. -/
theorem witnessPositiveMoment_eq_halfline_realPart (t L : ℝ) (s : ℕ) :
    (∫ x in Ioi (0:ℝ), witnessComplexMoment t L s (x:ℂ)).re =
      ∫ x in Ici (0:ℝ), W5.Phi (t+x)*((L*x)^s/(s.factorial:ℝ)) := by
  simp_rw [witnessComplexMoment_ofReal]
  rw [integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ)))
    (f:=fun x : ℝ => W5.Phi (t+x)*((L*x)^s/(s.factorial:ℝ))),
    Complex.ofReal_re,integral_Ici_eq_integral_Ioi]

#print axioms witnessPositiveMoment_eq_halfline_realPart

end Nuttall
