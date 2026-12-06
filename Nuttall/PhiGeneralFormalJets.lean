import Nuttall.PhiGeneralFormalODE
import Nuttall.PhiJetSeries
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

def phiFormalAuxiliaryJet (x : ℝ) (j : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.C ((-1:ℝ)^j) *
    Polynomial.aeval (phiFormalCoordinate x) (auxiliaryDerivativePolynomial j) *
      phiFormalWeight x

theorem phiFormalAuxiliaryJet_zero (x : ℝ) :
    phiFormalAuxiliaryJet x 0 = phiFormalWeight x := by
  simp [phiFormalAuxiliaryJet,auxiliaryDerivativePolynomial]

theorem phiFormalAuxiliaryJet_derivative (x : ℝ) (j : ℕ) :
    d⁄dX (phiFormalAuxiliaryJet x j) = phiFormalAuxiliaryJet x (j+1) := by
  unfold phiFormalAuxiliaryJet
  rw [Derivation.leibniz,Derivation.leibniz,PowerSeries.derivative_C,
    Derivation.comp_aeval_eq,phiFormalCoordinate_derivative,phiFormalWeight_derivative]
  simp only [smul_eq_mul,mul_zero,add_zero,auxiliaryDerivativePolynomial,map_sub,map_mul,
    Polynomial.aeval_X,Polynomial.aeval_C,PowerSeries.algebraMap_eq,pow_succ]
  have h : PowerSeries.C (-1:ℝ) = -1 := by rw [map_neg,map_one]
  rw [h]
  ring

theorem phiFormalAuxiliaryJet_iterate (x : ℝ) (j : ℕ) :
    (d⁄dX^[j]) (phiFormalWeight x) = phiFormalAuxiliaryJet x j := by
  induction j with
  | zero => rw [Function.iterate_zero_apply,phiFormalAuxiliaryJet_zero]
  | succ j ih => rw [Function.iterate_succ_apply',ih,phiFormalAuxiliaryJet_derivative]

private theorem phiFormalCoordinate_const_aeval (x : ℝ) (P : Polynomial ℝ) :
    (Polynomial.aeval (phiFormalCoordinate x) P).constantCoeff = P.eval x := by
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂,phiFormalCoordinate_constantCoeff]
  have h : PowerSeries.constantCoeff.comp (algebraMap ℝ ℝ⟦X⟧) = RingHom.id ℝ := by
    ext y
    simp [PowerSeries.algebraMap_eq]
  rw [h,Polynomial.eval₂_id]

theorem phiFormalAuxiliaryJet_const (x : ℝ) (j : ℕ) :
    (phiFormalAuxiliaryJet x j).constantCoeff =
      (-1:ℝ)^j*(auxiliaryDerivativePolynomial j).eval x := by
  simp only [phiFormalAuxiliaryJet,map_mul,PowerSeries.constantCoeff_C,
    phiFormalCoordinate_const_aeval,phiFormalWeight_constantCoeff,mul_one]

/-- Formal version of the normalized Φ summand. -/
def phiFormalKernelJet (x : ℝ) : ℝ⟦X⟧ :=
  -((d⁄dX (phiFormalWeight x)+phiFormalWeight x) *
    PowerSeries.C (1/2:ℝ))

theorem phiFormalKernelJet_iterate (x : ℝ) (j : ℕ) :
    (d⁄dX^[j]) (phiFormalKernelJet x) =
      -((phiFormalAuxiliaryJet x (j+1)+phiFormalAuxiliaryJet x j) *
        PowerSeries.C (1/2:ℝ)) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply,phiFormalKernelJet,phiFormalAuxiliaryJet_zero]
    rw [← phiFormalAuxiliaryJet_derivative,phiFormalAuxiliaryJet_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,map_neg,Derivation.leibniz,
      PowerSeries.derivative_C,map_add,phiFormalAuxiliaryJet_derivative,
      phiFormalAuxiliaryJet_derivative,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_comm]

/-- At every degree, the normalized formal coefficient recovers the
same polynomial as the analytic differentiation of the theta summand. -/
theorem phiFormalKernelJet_coeff (x : ℝ) (j : ℕ) :
    (j.factorial:ℝ)*PowerSeries.coeff j (phiFormalKernelJet x) =
      (phiJetPolynomial j).eval x := by
  rw [← PowerSeries.constantCoeff_iterate_derivative,phiFormalKernelJet_iterate]
  simp only [map_neg,map_mul,map_add,PowerSeries.constantCoeff_C,phiFormalAuxiliaryJet_const,
    phiJetPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,pow_succ]
  ring

#print axioms phiFormalKernelJet_coeff

end
end Nuttall
