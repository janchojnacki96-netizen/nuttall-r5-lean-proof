import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace Nuttall

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Gaussian density of the angular exponential with the two
radial Gaussian weights restored. -/
def bargmannComplexGaussian (A B C : ℝ) (z w : ℂ) : ℝ :=
  Real.exp (2*A-‖z‖^2-‖w‖^2+2*B*(z.re+w.re)+2*C*(z*w).re)

/-- The complex measure and product real measure give the same
two-coordinate Gaussian integral by the measure-preserving equivalence. -/
theorem bargmannComplexGaussian_lintegral_coordinates (A B C : ℝ) :
    (∫⁻ z : ℂ, ∫⁻ w : ℂ, ENNReal.ofReal (bargmannComplexGaussian A B C z w)) =
      ∫⁻ x : ℝ×ℝ, ∫⁻ y : ℝ×ℝ,
        ENNReal.ofReal (Real.exp (2*A-(x.1^2+x.2^2)-(y.1^2+y.2^2)
          +2*B*(x.1+y.1)+2*C*(x.1*y.1-x.2*y.2))) := by
  let e := Complex.measurableEquivRealProd
  have he := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb e.measurableEmbedding
  rw [← he]
  apply lintegral_congr
  intro z
  rw [← he]
  apply lintegral_congr
  intro w
  simp only [Complex.measurableEquivRealProd_apply,bargmannComplexGaussian,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  simp only [pow_two]

#print axioms bargmannComplexGaussian_lintegral_coordinates

end
end Nuttall
