import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitI.HomogeneousRow

open Polynomial
open scoped BigOperators

theorem right_kernel_of_det_zero {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ)
    (hdet : A.det = 0) :
    ∃ c : Fin p → ℂ, c ≠ 0 ∧ A.mulVec c = 0 := by
  classical
  have hni : ¬ Function.Injective A.mulVec := by
    intro hi
    have hu :=
      Matrix.mulVec_injective_iff_isUnit.mp hi
    have hd :=
      (Matrix.isUnit_iff_isUnit_det A).mp hu
    exact hd.ne_zero hdet
  by_contra hn
  apply hni
  intro x y heq
  by_contra hxy
  apply hn
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  rw [Matrix.mulVec_sub, heq, sub_self]

noncomputable def kernelPolynomial {p : ℕ}
    (c : Fin p → ℂ) : Polynomial ℂ :=
  ∑ j : Fin p, Polynomial.monomial j.val (c j)

theorem kernelPolynomial_coeff {p : ℕ}
    (c : Fin p → ℂ) (i : Fin p) :
    (kernelPolynomial c).coeff i.val = c i := by
  classical
  unfold kernelPolynomial
  rw [Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial i.val (c i)).coeff i.val := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        apply Polynomial.coeff_monomial_of_ne
        intro h
        exact hji (Fin.ext h.symm)
      · simp
    _ = c i := Polynomial.coeff_monomial_same _ _

theorem kernelPolynomial_natDegree_le {p : ℕ}
    (c : Fin p → ℂ) :
    (kernelPolynomial c).natDegree ≤ p - 1 := by
  unfold kernelPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply (Polynomial.natDegree_monomial_le (c j)).trans
  have H := j.isLt
  omega

theorem kernelPolynomial_eval {p : ℕ}
    (c : Fin p → ℂ) (w : ℂ) :
    (kernelPolynomial c).eval w =
      ∑ j : Fin p, c j * w ^ j.val := by
  simp only [kernelPolynomial,
    Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]

/-- Singularity supplies a nonzero polynomial
annihilating all p moment functionals.
No lower principal minor is assumed invertible. -/
theorem exists_moment_annihilator {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ)
    (L : Polynomial ℂ →ₗ[ℂ] ℂ)
    (hA : ∀ i j : Fin p,
      A i j = L (Polynomial.X ^ (i.val + j.val)))
    (hdet : A.det = 0) :
    ∃ c : Fin p → ℂ,
      c ≠ 0 ∧ A.mulVec c = 0 ∧
      kernelPolynomial c ≠ 0 ∧
      (kernelPolynomial c).natDegree ≤ p - 1 ∧
      ∀ i : Fin p,
        L (Polynomial.X ^ i.val *
          kernelPolynomial c) = 0 := by
  classical
  obtain ⟨c, hc, hker⟩ :=
    right_kernel_of_det_zero A hdet

  refine ⟨c, hc, hker, ?_,
    kernelPolynomial_natDegree_le c, ?_⟩
  · intro hP
    apply hc
    funext j
    have H := kernelPolynomial_coeff c j
    rw [hP, Polynomial.coeff_zero] at H
    exact H.symm
  · intro i
    calc
      L (Polynomial.X ^ i.val *
          kernelPolynomial c) =
          ∑ j : Fin p,
            L (Polynomial.monomial
              (i.val + j.val) (c j)) := by
        simp only [kernelPolynomial,
          Polynomial.X_pow_eq_monomial,
          Finset.mul_sum, map_sum,
          Polynomial.monomial_mul_monomial,
          one_mul]
      _ = ∑ j : Fin p, A i j * c j := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          L (Polynomial.monomial
              (i.val + j.val) (c j)) =
              L (c j • (Polynomial.X :
                Polynomial ℂ) ^ (i.val + j.val)) := by
            rw [Polynomial.X_pow_eq_monomial,
              Polynomial.smul_monomial,
              smul_eq_mul, mul_one]
          _ = A i j * c j := by
            rw [map_smul, ← hA i j,
              smul_eq_mul, mul_comm]
      _ = 0 := by
        simpa [Matrix.mulVec_apply_eq_sum]
          using congrFun hker i


end Nuttall.DeficitI.HomogeneousRow
