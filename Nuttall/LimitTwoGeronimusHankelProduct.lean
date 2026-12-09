import Nuttall.LimitTwoGeronimusScalar

/-! The scalar factor in §7.4 is exactly a product of two
physical Hankel ratios, before imposing any analytic estimates. -/

namespace Nuttall.LimitTwo

open Matrix

noncomputable def scalarHankelDet (h : ℕ → ℝ) (p a : ℕ) : ℝ :=
  (Matrix.of fun i j : Fin p => h (i.val+j.val+a)).det

theorem scalarHankelDet_one_eq_shiftedMatrix (h : ℕ → ℝ) (p : ℕ) :
    scalarHankelDet h p 1 = (shiftedMomentMatrix h p).det := by
  unfold scalarHankelDet shiftedMomentMatrix
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact congrArg h (by omega)

theorem geronimus_scalar_abs_product_eq {q : ℕ} (h : ℕ → ℝ) (hq : 0 < q)
    (hA : (shiftedMomentMatrix h q).det ≠ 0)
    (hB : (shiftedMomentMatrix h (q+1)).det ≠ 0)
    (hd : columnDifference (firstInverseColumn h q) (firstInverseColumn h (q+1)) 0 ≠ 0)
    (hD : scalarHankelDet h q 2 ≠ 0) :
    let c := firstInverseColumn h q
    let C := firstInverseColumn h (q+1)
    let d := columnDifference c C
    |momentPair h 0 d / d 0| * |c ⟨0,hq⟩| =
      |scalarHankelDet h (q+1) 0 / scalarHankelDet h q 2| *
        |scalarHankelDet h (q-1) 3 / scalarHankelDet h q 1| := by
  intro c C d
  have HE := geronimus_scalar_eq_determinant_ratio h c C
    (firstInverseColumn_equations h q hA) (firstInverseColumn_equations h (q+1) hB) hd hD
  have Hs : (Matrix.of (fun i j : Fin (q+1) => h (i.val+j.val))).det = scalarHankelDet h (q+1) 0 := by
    simp only [scalarHankelDet, Nat.add_zero]
  rw [HE, Hs]
  change |scalarHankelDet h (q+1) 0 / scalarHankelDet h q 2| *
    |firstInverseColumn h q ⟨0,hq⟩| = _
  congr 1
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  change |firstInverseColumn h (p+1) (0 : Fin (p+1))| = _
  rw [firstInverseColumn_zero_eq_principal_cofactor h p hA, scalarHankelDet_one_eq_shiftedMatrix]
  simp only [Nat.succ_sub_one, scalarHankelDet]
  congr 3
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, shiftedMomentMatrix, Fin.val_succ]
  exact congrArg h (by omega)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.geronimus_scalar_abs_product_eq
