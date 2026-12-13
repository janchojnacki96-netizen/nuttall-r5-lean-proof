import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex
noncomputable section

def c18Period (lam : ℝ) : ℂ :=
  2*(lam : ℂ)*(Real.pi : ℂ)*I

theorem c18_period_real (lam : ℝ) :
    (c18Period lam).re = 0 := by
  simp [c18Period,Complex.mul_re,Complex.mul_im]

theorem c18_period_exp
    (q p : ℕ) (lam : ℝ)
    (φ : ℂ)
    (hp : (q : ℝ)*lam = (p : ℝ)) :
    Complex.exp
      ((q : ℂ)*(φ+c18Period lam)) =
        Complex.exp ((q : ℂ)*φ) := by

  have hpC :
      (q : ℂ)*(lam : ℂ) = (p : ℂ) := by
    exact_mod_cast hp

  apply (Complex.exp_eq_exp_iff_exists_int).2

  refine ⟨(p : ℤ),?_⟩

  unfold c18Period

  push_cast

  linear_combination
    (2*(Real.pi : ℂ)*I)*hpC

end
end Nuttall.DeficitII
