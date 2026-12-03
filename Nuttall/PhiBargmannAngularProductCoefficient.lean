import Nuttall.PhiBargmannAngularTripleSeries
import Nuttall.PhiBargmannAngularCoefficient
import Nuttall.PhiBargmannCoefficientSelection

namespace Nuttall

open scoped ENNReal BigOperators

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

def bargmannTripleScalar (b d c : ℂ) (z : ℕ × ℕ × ℕ) : ℂ :=
  ((z.1.factorial:ℂ)⁻¹*b^z.1) *
    (((z.2.1.factorial:ℂ)⁻¹*d^z.2.1)*((z.2.2.factorial:ℂ)⁻¹*c^z.2.2))

private theorem bargmannAngularTripleProduct_eq_mode (b d c : ℂ) (z : ℕ × ℕ × ℕ) :
    bargmannAngularTaylorTerm (T:=T) b (1,0) z.1 *
        (bargmannAngularTaylorTerm d (0,1) z.2.1 *
          bargmannAngularTaylorTerm c (1,1) z.2.2) =
      bargmannTripleScalar b d c z •
        bargmannAngularMode (((z.1+z.2.2 : ℕ):ℤ),((z.2.1+z.2.2 : ℕ):ℤ)) := by
  simp only [bargmannAngularTaylorTerm,bargmannTripleScalar,smul_mul_assoc,mul_smul_comm,
    smul_smul,← bargmannAngularMode_add]
  congr 1
  all_goals first | ac_rfl | (congr 1; ext <;> simp [nsmul_eq_mul])

/-- The selected Fourier coefficient of the product of exponentials
is the finite triangular coefficient used in the Bargmann matrix. -/
theorem bargmannAngular_product_exponential_coefficient (b d c : ℂ) (i j : ℕ) :
    bargmannAngularCoefficient (T:=T) ((i:ℤ),(j:ℤ))
      (NormedSpace.exp (b • bargmannAngularMode (1,0)) *
        (NormedSpace.exp (d • bargmannAngularMode (0,1)) *
          NormedSpace.exp (c • bargmannAngularMode (1,1)))) =
    ∑ k ∈ Finset.range (min i j+1), bargmannTripleScalar b d c (i-k,j-k,k) := by
  have H := bargmannAngularTripleSeries_hasSum (T:=T) b d c
  simp_rw [bargmannAngularTripleProduct_eq_mode] at H
  have W := bargmannAngularCoefficient_hasSum (T:=T) ((i:ℤ),(j:ℤ))
    (fun z : ℕ×ℕ×ℕ => (((z.1+z.2.2:ℕ):ℤ),((z.2.1+z.2.2:ℕ):ℤ)))
    (bargmannTripleScalar b d c) H
  have E (z : ℕ×ℕ×ℕ) :
      ((i:ℤ),(j:ℤ)) = (((z.1+z.2.2:ℕ):ℤ),((z.2.1+z.2.2:ℕ):ℤ)) ↔
        z.1+z.2.2=i ∧ z.2.1+z.2.2=j := by
    simp only [Prod.mk.injEq,Nat.cast_inj]
    omega
  rw [← W.tsum_eq]
  simp_rw [E]
  exact bargmann_selected_expCoefficient i j (bargmannTripleScalar b d c)

#print axioms bargmannAngular_product_exponential_coefficient

end
end Nuttall
