import Nuttall.LimitTwoGammaBorder
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Exact gamma integral for the corrected Vandermonde in §4. -/
namespace Nuttall.LimitTwo
open Matrix MeasureTheory Set
open scoped BigOperators

private theorem pow_exp_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
  have H := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using H

private theorem pow_exp_integral (n : ℕ) :
    (∫ y in Ioi (0:ℝ), y^n * Real.exp (-y)) = (n.factorial : ℝ) := by
  have H := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_comm] using H.symm

private noncomputable def minorCoeff {p : ℕ} (u : Fin p → ℝ) (j : Fin (p+1)) : ℝ :=
  (-1 : ℝ)^(p+j.val) * ((momentBorder u (fun _ => 0)).submatrix
    (Fin.last p).succAbove j.succAbove).det

private theorem momentBorder_laplace {p : ℕ} (u : Fin p → ℝ) (a : Fin (p+1) → ℝ) :
    (momentBorder u a).det = ∑ j : Fin (p+1), minorCoeff u j * a j := by
  rw [Matrix.det_succ_row _ (Fin.last p)]
  apply Finset.sum_congr rfl
  intro j _
  have E : (momentBorder u a).submatrix (Fin.last p).succAbove j.succAbove =
      (momentBorder u (fun _ => 0)).submatrix (Fin.last p).succAbove j.succAbove := by
    ext i k
    simp [Matrix.submatrix_apply, Fin.succAbove_last, momentBorder]
  rw [E]
  simp only [minorCoeff, Fin.val_last, momentBorder, Fin.lastCases_last]
  ring

private theorem extendedVandermonde_eq_border {p : ℕ} (u : Fin p → ℝ) (y : ℝ) :
    vandermonde (Fin.snoc u y) = momentBorder u (fun j => y^j.val) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i <;>
    simp [Matrix.vandermonde_apply, momentBorder]

/-- Integrating the augmented determinant in its last node gives the
corrected Vandermonde exactly. There is no assumption of distinct nodes. -/
theorem correctedVandermonde_gamma_integral {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    (∫ y in Ioi (0:ℝ), (vandermonde (Fin.snoc u y)).det * (y^n * Real.exp (-y))) =
      ((n+p).factorial : ℝ) * (correctedVandermonde u n).det := by
  have E (y : ℝ) : (vandermonde (Fin.snoc u y)).det * (y^n * Real.exp (-y)) =
      ∑ j : Fin (p+1), minorCoeff u j * (y^(n+j.val) * Real.exp (-y)) := by
    rw [extendedVandermonde_eq_border, momentBorder_laplace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _ => (pow_exp_integrable (n+j.val)).const_mul _),
    correctedVandermonde_det_momentBorder, momentBorder_laplace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, pow_exp_integral]
  unfold factorialMoment
  have H : ((n+p).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Adding the gamma variable appends just the factors Y−uᵢ. -/
theorem det_vandermonde_snoc {p : ℕ} (u : Fin p → ℝ) (y : ℝ) :
    (vandermonde (Fin.snoc u y)).det = (vandermonde u).det * ∏ i : Fin p, (y-u i) := by
  let us : Fin (p+1) → ℝ := Fin.snoc u y
  change (vandermonde us).det = _
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have En : (∏ j ∈ Finset.Ioi (Fin.last p), (us j - us (Fin.last p))) = 1 := by
    have E : Finset.Ioi (Fin.last p) = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
      intro h
      have hh := Fin.val_fin_lt.mpr h
      have hj := j.isLt
      simp only [Fin.val_last] at hh
      omega
    rw [E, Finset.prod_empty]
  rw [En, mul_one]
  have H (i : Fin p) :
      (∏ j ∈ Finset.Ioi i.castSucc, (us j - us i.castSucc)) =
        (∏ j ∈ Finset.Ioi i, (u j-u i)) * (y-u i) := by
    rw [show Finset.Ioi i.castSucc = Finset.univ.filter (fun j => i.castSucc < j) by ext; simp]
    rw [Finset.prod_filter, Fin.prod_univ_castSucc]
    simp only [us, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_lt_last, ite_true]
    rw [← Finset.prod_filter]
    have E : Finset.univ.filter (fun j : Fin p => i < j) = Finset.Ioi i := by
      ext j
      simp
    rw [E]
  simp_rw [H, Finset.prod_mul_distrib]

/-- The non-ratio version of the gamma factor in (4.1).
It avoids singular expressions at the endpoint Y=0. -/
theorem correctedVandermonde_det_gamma_factor {p : ℕ} (u : Fin p → ℝ) (n : ℕ) :
    ((n+p).factorial : ℝ) * (correctedVandermonde u n).det =
      (vandermonde u).det *
        ∫ y in Ioi (0:ℝ), (∏ i : Fin p, (y-u i)) * (y^n * Real.exp (-y)) := by
  rw [← correctedVandermonde_gamma_integral]
  simp_rw [det_vandermonde_snoc, mul_assoc]
  exact integral_const_mul _ _

#print axioms correctedVandermonde_gamma_integral
#print axioms correctedVandermonde_det_gamma_factor
end Nuttall.LimitTwo
