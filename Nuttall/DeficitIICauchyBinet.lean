import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.EquivFin

namespace Nuttall.DeficitII

open Polynomial
open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]
variable {p k : ℕ}

/-- An explicit enumeration of a subset of cardinality k. -/
def cbIndex (s : Finset (Fin p))
    (hs : s.card = k) : Fin k → Fin p :=
  fun i => ((Finset.equivFinOfCardEq hs).symm i).val

/-- Polynomial Sylvester identity for rectangular matrices. -/
theorem cb_polynomial_sylvester
    (U : Matrix (Fin p) (Fin k) R)
    (V : Matrix (Fin k) (Fin p) R) :
    (1 + (X : R[X]) • (U * V).map C).det =
      (1 + (X : R[X]) • (V * U).map C).det := by
  simpa only [
    Matrix.smul_mul,
    Matrix.mul_smul,
    Matrix.map_mul
  ] using
    (Matrix.det_one_add_mul_comm
      ((X : R[X]) • U.map C)
      (V.map C))

/-- The coefficient of maximal possible degree is
the full determinant, including dimension zero. -/
theorem cb_coeff_top
    (W : Matrix (Fin k) (Fin k) R) :
    ((1 + (X : R[X]) • W.map C).det).coeff k =
      W.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hfull :
      (Finset.univ : Finset (Fin k)).powersetCard k =
        {Finset.univ} := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self
        (Finset.univ : Finset (Fin k))
  rw [hfull, Finset.sum_singleton]
  let e : (Finset.univ : Finset (Fin k)) ≃ Fin k :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun i => Subtype.ext rfl
      right_inv := fun i => rfl }
  exact Matrix.det_submatrix_equiv_self e W

/-- Comparing coefficient k in polynomial Sylvester
gives the sum over principal minors of U * V. -/
theorem cb_det_mul_eq_sum_restricted
    (U : Matrix (Fin p) (Fin k) R)
    (V : Matrix (Fin k) (Fin p) R) :
    (V * U).det =
      ∑ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ((U * V).submatrix
          (Subtype.val : s → Fin p)
          (Subtype.val : s → Fin p)).det := by
  calc
    (V * U).det =
        ((1 + (X : R[X]) • (V * U).map C).det).coeff k :=
      (cb_coeff_top (V * U)).symm
    _ = ((1 + (X : R[X]) • (U * V).map C).det).coeff k :=
      congrArg (fun P : R[X] => P.coeff k)
        (cb_polynomial_sylvester U V).symm
    _ = _ :=
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors
        (U * V) k

/-- Each restricted product factors into two square
determinants, using the same enumeration on both sides. -/
theorem cb_minor_factor
    (U : Matrix (Fin p) (Fin k) R)
    (V : Matrix (Fin k) (Fin p) R)
    (s : Finset (Fin p))
    (hs : s.card = k) :
    ((U * V).submatrix
      (Subtype.val : s → Fin p)
      (Subtype.val : s → Fin p)).det =
      (U.submatrix (cbIndex s hs) id).det *
      (V.submatrix id (cbIndex s hs)).det := by
  let e : Fin k ≃ s :=
    (Finset.equivFinOfCardEq hs).symm
  let W : Matrix s s R :=
    (U * V).submatrix Subtype.val Subtype.val
  calc
    W.det = (W.submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e W).symm
    _ = ((U.submatrix (cbIndex s hs) id) *
          (V.submatrix id (cbIndex s hs))).det := by
      congr 1
      change
        (U * V).submatrix
          (cbIndex s hs) (cbIndex s hs) =
        U.submatrix (cbIndex s hs) id *
          V.submatrix id (cbIndex s hs)
      exact
        (Matrix.submatrix_mul_equiv U V
          (cbIndex s hs)
          (Equiv.refl (Fin k))
          (cbIndex s hs)).symm
    _ = _ := Matrix.det_mul _ _

/-- Rectangular Cauchy–Binet over any commutative ring.
No assumptions on p, k or invertibility. -/
theorem cb_det_mul_eq_sum_rectangular_minors
    (U : Matrix (Fin p) (Fin k) R)
    (V : Matrix (Fin k) (Fin p) R) :
    (V * U).det =
      ∑ s ∈ ((Finset.univ : Finset (Fin p))
        .powersetCard k).attach,
        (U.submatrix
          (cbIndex s.val
            (Finset.mem_powersetCard.mp s.property).2)
          id).det *
        (V.submatrix id
          (cbIndex s.val
            (Finset.mem_powersetCard.mp s.property).2)).det := by
  calc
    (V * U).det =
        ∑ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
          ((U * V).submatrix
            (Subtype.val : s → Fin p)
            (Subtype.val : s → Fin p)).det :=
      cb_det_mul_eq_sum_restricted U V
    _ = ∑ s ∈ ((Finset.univ : Finset (Fin p))
          .powersetCard k).attach,
          ((U * V).submatrix
            (Subtype.val : s.val → Fin p)
            (Subtype.val : s.val → Fin p)).det :=
      (Finset.sum_attach _
        (fun s : Finset (Fin p) =>
          ((U * V).submatrix
            (Subtype.val : s → Fin p)
            (Subtype.val : s → Fin p)).det)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact cb_minor_factor U V s.val
        (Finset.mem_powersetCard.mp s.property).2

end

end Nuttall.DeficitII
