import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

def phiFormalExp (g : ℝ⟦X⟧) : ℝ⟦X⟧ := (PowerSeries.exp ℝ).subst g

theorem phiFormalExp_derivative {g : ℝ⟦X⟧} (hg : g.constantCoeff = 0) :
    d⁄dX (phiFormalExp g) = phiFormalExp g * d⁄dX g := by
  rw [phiFormalExp, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
    PowerSeries.derivative_exp]

theorem phiFormalExp_constantCoeff {g : ℝ⟦X⟧} (hg : g.constantCoeff = 0) :
    (phiFormalExp g).constantCoeff = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst g) = _
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg, PowerSeries.constantCoeff_exp, map_one]

/-- Formal version of x exp(4s), at fixed x. -/
def phiFormalCoordinate (x : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.C x * phiFormalExp (PowerSeries.C (4:ℝ) * PowerSeries.X)

theorem phiFormalCoordinate_constantCoeff (x : ℝ) :
    (phiFormalCoordinate x).constantCoeff = x := by
  rw [phiFormalCoordinate,map_mul,PowerSeries.constantCoeff_C,phiFormalExp_constantCoeff (by simp),mul_one]

theorem phiFormalCoordinate_derivative (x : ℝ) :
    d⁄dX (phiFormalCoordinate x) = PowerSeries.C (4:ℝ)*phiFormalCoordinate x := by
  rw [phiFormalCoordinate,Derivation.leibniz,PowerSeries.derivative_C,smul_eq_mul,smul_eq_mul,
    mul_zero,add_zero,phiFormalExp_derivative (by simp),Derivation.leibniz,
    PowerSeries.derivative_C,PowerSeries.derivative_X,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_one]
  ring

/-- Formal exponential weight after dividing out its value at the base point. -/
def phiFormalWeight (x : ℝ) : ℝ⟦X⟧ :=
  phiFormalExp (PowerSeries.C (5:ℝ)*PowerSeries.X-(phiFormalCoordinate x-PowerSeries.C x))

theorem phiFormalWeight_constantCoeff (x : ℝ) :
    (phiFormalWeight x).constantCoeff = 1 := by
  rw [phiFormalWeight,phiFormalExp_constantCoeff]
  simp [phiFormalCoordinate_constantCoeff]

theorem phiFormalWeight_derivative (x : ℝ) :
    d⁄dX (phiFormalWeight x) = (PowerSeries.C (5:ℝ)-PowerSeries.C (4:ℝ)*phiFormalCoordinate x) *
      phiFormalWeight x := by
  rw [phiFormalWeight,phiFormalExp_derivative (by simp [phiFormalCoordinate_constantCoeff]),
    map_sub,map_sub,Derivation.leibniz,PowerSeries.derivative_C,PowerSeries.derivative_X,
    phiFormalCoordinate_derivative,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_one]
  simp only [PowerSeries.derivative_C,sub_zero]
  exact mul_comm _ _

#print axioms phiFormalCoordinate_derivative
#print axioms phiFormalWeight_derivative

end
end Nuttall
