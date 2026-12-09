import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

namespace Nuttall

open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- Product of two circular characters, as a continuous map. -/
def bargmannAngularMode (i : ℤ × ℤ) : C(AddCircle T × AddCircle T, ℂ) :=
  ((fourier i.1).comp ⟨Prod.fst,continuous_fst⟩) *
  ((fourier i.2).comp ⟨Prod.snd,continuous_snd⟩)

abbrev bargmannAngularMeasure : Measure (AddCircle T × AddCircle T) :=
  (@AddCircle.haarAddCircle T _).prod (@AddCircle.haarAddCircle T _)

abbrev bargmannAngularModeLp (i : ℤ × ℤ) : Lp ℂ 2 (bargmannAngularMeasure (T:=T)) :=
  ContinuousMap.toLp 2 bargmannAngularMeasure ℂ (bargmannAngularMode i)

/-- The product Haar measure makes the product characters
orthonormal, using only the two one-circle identities. -/
theorem bargmannAngularMode_orthonormal :
    Orthonormal ℂ (bargmannAngularModeLp (T:=T)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have E (m n : ℤ) :
      (∫ x : AddCircle T, fourier n x * conj (fourier m x)
        ∂AddCircle.haarAddCircle) = if m = n then 1 else 0 := by
    have H := orthonormal_iff_ite.mp (orthonormal_fourier (T:=T)) m n
    rw [ContinuousMap.inner_toLp] at H
    exact H
  rw [ContinuousMap.inner_toLp]
  have F (z : AddCircle T × AddCircle T) :
      bargmannAngularMode j z * conj (bargmannAngularMode i z) =
      (fourier j.1 z.1 * conj (fourier i.1 z.1)) *
        (fourier j.2 z.2 * conj (fourier i.2 z.2)) := by
    simp only [bargmannAngularMode, ContinuousMap.mul_apply, ContinuousMap.comp_apply, map_mul,
      ContinuousMap.coe_mk]
    ring
  simp_rw [F]
  let f (z : AddCircle T) := fourier j.1 z * conj (fourier i.1 z)
  let g (z : AddCircle T) := fourier j.2 z * conj (fourier i.2 z)
  change (∫ z : AddCircle T × AddCircle T, f z.1*g z.2
    ∂((@AddCircle.haarAddCircle T _).prod (@AddCircle.haarAddCircle T _))) = _
  rw [MeasureTheory.integral_prod_mul f g]
  simp only [f,g,E]
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;> simp [h₁,h₂]

/-- Finite Bessel inequality for the rectangular array of selected
circular modes. The finite set can be chosen independently of f. -/
theorem bargmannAngular_finiteBessel (s : Finset (ℤ × ℤ))
    (f : Lp ℂ 2 (bargmannAngularMeasure (T:=T))) :
    ∑ i ∈ s, ‖inner ℂ (bargmannAngularModeLp i) f‖^2 ≤ ‖f‖^2 :=
  Orthonormal.sum_inner_products_le (s:=s) f (bargmannAngularMode_orthonormal (T:=T))

#print axioms bargmannAngular_finiteBessel

end
end Nuttall
