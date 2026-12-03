import Nuttall.PhiBargmannAngularAlgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace Nuttall

open scoped ENNReal

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- The Taylor series of a scaled angular mode converges absolutely
in the sup-norm of continuous functions on the torus. -/
def bargmannAngularTaylorTerm (c : ℂ) (i : ℤ × ℤ) (n : ℕ) :
    C(AddCircle T × AddCircle T, ℂ) :=
  ((n.factorial:ℂ)⁻¹*c^n) • bargmannAngularMode (n • i)

theorem bargmannAngularTaylorTerm_hasSum (c : ℂ) (i : ℤ × ℤ) :
    HasSum (bargmannAngularTaylorTerm (T:=T) c i)
      (NormedSpace.exp (c • bargmannAngularMode i)) := by
  convert! (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ)
    (c • bargmannAngularMode (T:=T) i)) using 1
  funext n
  simp only [bargmannAngularTaylorTerm,bargmannAngularMode_scaledTaylor,smul_smul]

theorem bargmannAngularTaylorTerm_norm_summable (c : ℂ) (i : ℤ × ℤ) :
    Summable (fun n => ‖bargmannAngularTaylorTerm (T:=T) c i n‖) := by
  simpa only [bargmannAngularTaylorTerm,bargmannAngularMode_scaledTaylor,smul_smul] using
    (NormedSpace.norm_expSeries_summable' (𝕂:=ℂ) (c • bargmannAngularMode (T:=T) i))

#print axioms bargmannAngularTaylorTerm_hasSum

end
end Nuttall
