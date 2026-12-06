import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

noncomputable def phasePolarWeight {ι : Type*} [Fintype ι] (z : ι → ℂ) (u : ι → ℕ) :=
  ∏ i, ‖z i‖ ^ u i

noncomputable def phasePolarAngle {ι : Type*} [Fintype ι] (z : ι → ℂ) (u : ι → ℕ) :=
  ∑ i, (u i:ℝ)*(z i).arg

/-- Each complex matrix monomial is the absolute matrix weight
times the phase exponential. This identity includes zero ratios. -/
theorem phasePolar_monomial {ι : Type*} [Fintype ι] (z : ι → ℂ) (u : ι → ℕ) :
    (∏ i, z i ^ u i) =
      (phasePolarWeight z u:ℂ)*Complex.exp ((phasePolarAngle z u:ℂ)*Complex.I) := by
  classical
  calc
    _ = ∏ i, (((‖z i‖:ℝ):ℂ)*Complex.exp (((z i).arg:ℂ)*Complex.I)) ^ u i := by
      exact Finset.prod_congr rfl fun i _ =>
        congrArg (fun x : ℂ => x ^ u i) (Complex.norm_mul_exp_arg_mul_I (z i)).symm
    _ = _ := by
      simp only [mul_pow,Finset.prod_mul_distrib,phasePolarWeight,phasePolarAngle,
        Complex.ofReal_prod,Complex.ofReal_pow]
      congr 1
      simp_rw [← Complex.exp_nat_mul]
      rw [← Complex.exp_sum]
      congr 1
      simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Finset.sum_mul,mul_assoc]

/-- The real part of the normalized finite matrix sum is precisely
the weighted cosine mean. The positive denominator is the same
absolute sum that appears in the determinant argument. -/
theorem phasePolar_weighted_cos {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (S : Finset (ι → ℕ)) (Z : ℝ) (hz : Z≠0)
    (hZ : Z=∑ u∈S, phasePolarWeight z u) :
    ((∑ u∈S, ∏ i, z i ^ u i) / (Z:ℂ)).re =
      ∑ u∈S, (phasePolarWeight z u/Z)*Real.cos (phasePolarAngle z u) := by
  rw [div_eq_mul_inv, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [phasePolar_monomial]
  have hdiv :
      (phasePolarWeight z u : ℂ) * Complex.exp ((phasePolarAngle z u : ℂ) * Complex.I)
          * (Z : ℂ)⁻¹ =
        ((phasePolarWeight z u / Z : ℝ) : ℂ) *
          Complex.exp ((phasePolarAngle z u : ℂ) * Complex.I) := by
    push_cast
    rw [div_eq_mul_inv, mul_right_comm]
  rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

#print axioms phasePolar_monomial
#print axioms phasePolar_weighted_cos

end Nuttall
