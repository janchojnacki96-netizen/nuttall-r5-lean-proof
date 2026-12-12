import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Polynomial Matrix
open scoped Polynomial BigOperators Matrix

noncomputable section

abbrev CDFunctional := ℂ[X] →ₗ[ℂ] ℂ

def cdMoment (ℓ : CDFunctional) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ℓ (X^(i.val+j.val))

def cdBorder (ℓ : CDFunctional) (n : ℕ) :
    Fin n → ℂ :=
  fun i => ℓ (X^(i.val+n))

def cdPoly {n : ℕ} (c : Fin n → ℂ) : ℂ[X] :=
  ∑ i, C (c i) * X^i.val

def cdLower (ℓ : CDFunctional) (n : ℕ) :
    Fin n → ℂ :=
  (cdMoment ℓ n)⁻¹ *ᵥ cdBorder ℓ n

def cdMonic (ℓ : CDFunctional) (n : ℕ) : ℂ[X] :=
  X^n - cdPoly (cdLower ℓ n)

def cdNorm (ℓ : CDFunctional) (n : ℕ) : ℂ :=
  ℓ (cdMonic ℓ n ^ 2)

theorem cd_poly_coeff_in {n : ℕ}
    (c : Fin n → ℂ) (i : Fin n) :
    (cdPoly c).coeff i.val = c i := by
  classical
  unfold cdPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro j _ hj
    have hne : i.val ≠ j.val :=
      fun h => hj (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hne]
  · simp

theorem cd_poly_coeff_ge {n k : ℕ}
    (c : Fin n → ℂ) (hk : n ≤ k) :
    (cdPoly c).coeff k = 0 := by
  unfold cdPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hne : k ≠ i.val := by
    have := i.isLt
    omega
  simp [Polynomial.coeff_C_mul_X_pow, hne]

theorem cd_monic_coeff (ℓ : CDFunctional) (n : ℕ) :
    (cdMonic ℓ n).coeff n = 1 := by
  simp [cdMonic,
    cd_poly_coeff_ge (cdLower ℓ n) le_rfl]

theorem cd_monic_coeff_above (ℓ : CDFunctional)
    {n k : ℕ} (hk : n < k) :
    (cdMonic ℓ n).coeff k = 0 := by
  simp [cdMonic, ne_of_gt hk,
    cd_poly_coeff_ge (cdLower ℓ n) hk.le]

theorem cd_monic_degree (ℓ : CDFunctional) (n : ℕ) :
    (cdMonic ℓ n).Monic ∧
      (cdMonic ℓ n).natDegree = n := by
  have hb : (cdMonic ℓ n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2
      (fun _ hk => cd_monic_coeff_above ℓ hk)
  have hc := cd_monic_coeff ℓ n
  exact ⟨
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one
      n hb hc,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      hb (by rw [hc]; exact one_ne_zero)⟩

/-- Bilinear, not sesquilinear, pairing. -/
theorem cd_pair_C (ℓ : CDFunctional)
    (P Q : ℂ[X]) (a : ℂ) :
    ℓ (P*(C a*Q)) = a*ℓ (P*Q) := by
  rw [show P*(C a*Q) = a • (P*Q) by
        rw [Polynomial.smul_eq_C_mul]
        ring,
    map_smul] <;> rfl

theorem cd_pair_poly (ℓ : CDFunctional)
    (P : ℂ[X]) {n : ℕ} (c : Fin n → ℂ) :
    ℓ (P*cdPoly c) =
      ∑ i, ℓ (P*X^i.val)*c i := by
  unfold cdPoly
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cd_pair_C, mul_comm]

theorem cd_moment_poly (ℓ : CDFunctional)
    {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    ℓ (X^i.val*cdPoly c) =
      (cdMoment ℓ n *ᵥ c) i := by
  rw [cd_pair_poly]
  simp only [cdMoment, Matrix.mulVec,
    dotProduct, ← pow_add]

theorem cd_moment_solve
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0)
    (b : Fin n → ℂ) :
    cdMoment ℓ n *ᵥ ((cdMoment ℓ n)⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hM),
    Matrix.one_mulVec]

theorem cd_monic_orthogonal
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0)
    (i : Fin n) :
    ℓ (X^i.val * cdMonic ℓ n) = 0 := by
  have H := congrFun
    (cd_moment_solve ℓ n hM (cdBorder ℓ n)) i
  change (cdMoment ℓ n *ᵥ cdLower ℓ n) i =
    cdBorder ℓ n i at H
  rw [cdMonic, mul_sub, map_sub,
    cd_moment_poly, ← pow_add]
  exact sub_eq_zero.mpr H.symm

theorem cd_orthog_poly
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0)
    (c : Fin n → ℂ) :
    ℓ (cdMonic ℓ n * cdPoly c) = 0 := by
  rw [cd_pair_poly]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm (cdMonic ℓ n),
    cd_monic_orthogonal ℓ n hM i, zero_mul]

theorem cd_norm_eq_last_moment
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0) :
    cdNorm ℓ n = ℓ (cdMonic ℓ n * X^n) := by
  unfold cdNorm
  rw [pow_two]
  change ℓ (cdMonic ℓ n *
    (X^n-cdPoly (cdLower ℓ n))) = _
  rw [mul_sub, map_sub,
    cd_orthog_poly ℓ n hM, sub_zero]

/-- Exact h_n = det M_(n+1) / det M_n.
No positivity or Hermitian structure is needed.
The case n=0 includes the empty determinant. -/
theorem cd_norm_ratio
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0) :
    cdNorm ℓ n =
      (cdMoment ℓ (n+1)).det / (cdMoment ℓ n).det := by
  classical
  let A := cdMoment ℓ n
  let B : Matrix (Fin n) (Fin 1) ℂ :=
    fun i _ => cdBorder ℓ n i
  let D : Matrix (Fin 1) (Fin 1) ℂ :=
    fun _ _ => ℓ (X^(n+n))
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) :=
    finSumFinEquiv

  have he : (cdMoment ℓ (n+1)).submatrix e e =
      Matrix.fromBlocks A B B.transpose D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · have hj : j.val = 0 := by
        have := j.isLt
        omega
      change ℓ (X^(i.val+(n+j.val))) =
        ℓ (X^(i.val+n))
      rw [hj, add_zero]
    · have hi : i.val = 0 := by
        have := i.isLt
        omega
      change ℓ (X^((n+i.val)+j.val)) =
        ℓ (X^(j.val+n))
      rw [hi, add_zero, Nat.add_comm n j.val]
    · have hi : i.val = 0 := by
        have := i.isLt
        omega
      have hj : j.val = 0 := by
        have := j.isLt
        omega
      change ℓ (X^((n+i.val)+(n+j.val))) =
        ℓ (X^(n+n))
      rw [hi, hj, add_zero]

  have hcol (i : Fin n) :
      (A⁻¹*B) i 0 = cdLower ℓ n i := by
    rfl

  have hschur :
      (D - B.transpose * A⁻¹ * B) 0 0 =
        cdNorm ℓ n := by
    rw [Matrix.mul_assoc, Matrix.sub_apply,
      Matrix.mul_apply]
    simp only [hcol]
    change ℓ (X^(n+n)) -
      (∑ i, cdBorder ℓ n i * cdLower ℓ n i) = _
    rw [cd_norm_eq_last_moment ℓ n hM]
    change _ = ℓ ((X^n-cdPoly (cdLower ℓ n))*X^n)
    rw [sub_mul, map_sub, ← pow_add,
      mul_comm (cdPoly (cdLower ℓ n)) (X^n),
      cd_pair_poly]
    simp only [cdBorder, ← pow_add, Nat.add_comm n]

  letI : Invertible A :=
    Matrix.invertibleOfIsUnitDet A
      (isUnit_iff_ne_zero.mpr hM)

  have H := Matrix.det_fromBlocks₁₁
    A B B.transpose D
  rw [Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_one,hschur] at H

  have hdet : (cdMoment ℓ (n+1)).det =
      (Matrix.fromBlocks A B B.transpose D).det := by
    rw [← he, Matrix.det_submatrix_equiv_self]

  apply (eq_div_iff hM).2
  change cdNorm ℓ n * A.det =
    (cdMoment ℓ (n+1)).det
  rw [hdet, H, mul_comm]

theorem cd_norm_ne_zero
    (ℓ : CDFunctional) (n : ℕ)
    (hM : (cdMoment ℓ n).det ≠ 0)
    (hM' : (cdMoment ℓ (n+1)).det ≠ 0) :
    cdNorm ℓ n ≠ 0 := by
  rw [cd_norm_ratio ℓ n hM]
  exact div_ne_zero hM' hM

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.cd_monic_degree
#print axioms Nuttall.DeficitII.cd_monic_orthogonal
#print axioms Nuttall.DeficitII.cd_norm_ratio
#print axioms Nuttall.DeficitII.cd_norm_ne_zero
