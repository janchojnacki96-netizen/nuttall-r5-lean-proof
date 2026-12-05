import Nuttall.PairedProductMeasure
import Nuttall.TripleDeterminantSymmetry

namespace Nuttall

open MeasureTheory
open scoped BigOperators

/-- Each term in the triple Leibniz expansion pairs one x and one y
coordinate, and its absolute integral is finite by product integrability. -/
theorem integrable_tripleDeterminant {n : ℕ} (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν]
    (p q : Fin n → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hpair : ∀ i j, Integrable (fun z : ℝ × ℝ => p i z.1*F z.1 z.2*q j z.2)
      (μ.prod ν)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      tripleDeterminant p q F z.1 z.2)
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => ν))) := by
  classical
  simp only [tripleDeterminant, Matrix.det_apply', Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply integrable_finsetSum
  intro υ _
  apply integrable_finsetSum
  intro τ _
  apply integrable_finsetSum
  intro σ _
  let f (i : Fin n) (z : ℝ × ℝ) :=
    p (σ i) z.1*F z.1 z.2*q (υ.symm (τ.symm i)) z.2
  have H := (measurePreserving_pairCoordinates μ ν τ.symm).integrable_comp_of_integrable
    (Integrable.fintype_prod (f := f) fun i => hpair (σ i) (υ.symm (τ.symm i)))
  have he (x y : Fin n → ℝ) :
      (∏ i, f i (x i, y (τ.symm i))) =
        (∏ i, p (σ i) (x i)) *
          (∏ i, F (x (τ i)) (y i)) *
          (∏ i, q i (y (υ i))) := by
    simp only [f,Finset.prod_mul_distrib]
    congr 1
    · congr 1
      rw [← Equiv.prod_comp τ (fun i => F (x i) (y (τ.symm i)))]
      simp [Function.comp_def]
    · rw [← Equiv.prod_comp (υ.trans τ) (fun i => q (υ.symm (τ.symm i)) (y (τ.symm i)))]
      simp [Function.comp_def]
  let c : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
    ((Equiv.Perm.sign υ : ℤ) : ℝ)
  refine (H.const_mul c).congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [Function.comp_def,c]
  rw [he]
  ring

#print axioms integrable_tripleDeterminant

end Nuttall
