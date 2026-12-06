import Nuttall.LimitTwoMomentWronskian
import Nuttall.LimitTwoGeronimusScalar
import Nuttall.KernelTailPersistence

/-! Specialization of the exact Geronimus identities to the actual theta moments. -/
namespace Nuttall.LimitTwo

open Matrix

noncomputable def thetaMoment (t : ℝ) (i : ℕ) : ℝ := psi (i+1) t
noncomputable def signedThetaHankel (p m : ℕ) (t : ℝ) : ℝ :=
  kernelMinorSign p * wronskian (psi m) p t

theorem thetaShiftedMoment_det (q : ℕ) (t : ℝ) :
    (shiftedMomentMatrix (thetaMoment t) q).det = wronskian (psi (2*q)) q t := by
  have E : shiftedMomentMatrix (thetaMoment t) q = psiMomentBlock q 2 t := by
    ext i j
    simp only [shiftedMomentMatrix, thetaMoment, psiMomentBlock]
    congr 1
    omega
  rw [E, psiMomentBlock_det]
  cases q with
  | zero => simp [wronskian]
  | succ q => rw [show 2+2*(q+1-1) = 2*(q+1) by omega]

theorem thetaMoment_principal_det (q : ℕ) (t : ℝ) :
    ((shiftedMomentMatrix (thetaMoment t) (q+1)).submatrix Fin.succ Fin.succ).det =
      wronskian (psi (2*(q+1))) q t := by
  have E : (shiftedMomentMatrix (thetaMoment t) (q+1)).submatrix Fin.succ Fin.succ =
      psiMomentBlock q 4 t := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.val_succ, shiftedMomentMatrix,
      thetaMoment, psiMomentBlock]
    congr 1
    omega
  rw [E, psiMomentBlock_det]
  cases q with
  | zero => simp [wronskian]
  | succ q => rw [show 4+2*(q+1-1) = 2*(q+1+1) by omega]

private theorem wRatio_eq_signed (p m : ℕ) (t : ℝ) :
    wronskian (psi m) (p+1) t / wronskian (psi m) p t =
      (-1 : ℝ)^p * (signedThetaHankel (p+1) m t / signedThetaHankel p m t) := by
  have hK : kernelMinorSign p ≠ 0 := by
    unfold kernelMinorSign
    exact pow_ne_zero _ (by norm_num)
  have hp : (-1 : ℝ)^p * (-1 : ℝ)^p = 1 := by rw [← pow_add]; rw [show p+p=2*p by omega, pow_mul]; norm_num
  have hsuc : kernelMinorSign (p+1) = (-1 : ℝ)^p * kernelMinorSign p := by
    unfold kernelMinorSign
    simp only [← Nat.choose_two_right]
    rw [show (p+1).choose 2 = p + p.choose 2 by simp [Nat.choose_succ_succ' p 1], pow_add]
  simp only [signedThetaHankel, hsuc]
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, hp, one_mul, mul_div_mul_left _ _ hK]

/-- At each positive point and under RR, the first inverse column's
constant has its prescribed sign and a strictly positive magnitude. -/
theorem thetaFirstInverseColumn_zero {p r : ℕ} (hRR : reverseSignRegular (psi (2*(p+1))) r)
    (hpr : p+1 < r) {t : ℝ} (ht : 0 < t) :
    firstInverseColumn (thetaMoment t) (p+1) 0 =
      (-1 : ℝ)^p * (signedThetaHankel p (2*(p+1)) t /
        signedThetaHankel (p+1) (2*(p+1)) t) ∧
    0 < signedThetaHankel p (2*(p+1)) t / signedThetaHankel (p+1) (2*(p+1)) t := by
  have hP : 0 < signedThetaHankel p (2*(p+1)) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht
  have hS : 0 < signedThetaHankel (p+1) (2*(p+1)) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by omega) hpr ht
  have hS' := mul_ne_zero_iff.mp hS.ne'
  rw [firstInverseColumn_zero_eq_principal_cofactor _ _ (by
       rw [thetaShiftedMoment_det]; exact hS'.2), thetaMoment_principal_det, thetaShiftedMoment_det]
  refine ⟨?_, div_pos hP hS⟩
  have W := wRatio_eq_signed p (2*(p+1)) t
  have E := congrArg (fun x : ℝ => x⁻¹) W
  simp only [inv_div, _root_.mul_inv_rev] at E
  rw [E, mul_comm, ← inv_pow, inv_neg, inv_one]

theorem thetaGamma_negOne_pow_mul_ratio (q : ℕ) (t : ℝ)
    (hd : columnDifference (firstInverseColumn (thetaMoment t) q)
      (firstInverseColumn (thetaMoment t) (q+1)) 0 ≠ 0)
    (hA : (shiftedMomentMatrix (thetaMoment t) q).det ≠ 0)
    (hB : (shiftedMomentMatrix (thetaMoment t) (q+1)).det ≠ 0)
    (hW : wronskian (psi (2*q+1)) q t ≠ 0) :
    momentPair (thetaMoment t) 0 (columnDifference (firstInverseColumn (thetaMoment t) q)
      (firstInverseColumn (thetaMoment t) (q+1))) /
      columnDifference (firstInverseColumn (thetaMoment t) q)
        (firstInverseColumn (thetaMoment t) (q+1)) 0 =
      (-1 : ℝ)^q * (signedThetaHankel (q+1) (2*q+1) t / signedThetaHankel q (2*q+1) t) := by
  have E : (Matrix.of (fun i j : Fin q => thetaMoment t (i.val+j.val+2))).det =
      wronskian (psi (2*q+1)) q t := by
    have H : Matrix.of (fun i j : Fin q => thetaMoment t (i.val+j.val+2)) =
        psiMomentBlock q 3 t := by
      ext i j
      simp only [Matrix.of_apply, thetaMoment, psiMomentBlock]
      congr 1
      omega
    rw [H, psiMomentBlock_det]
    cases q with
    | zero => simp [wronskian]
    | succ q => rw [show 3+2*(q+1-1) = 2*(q+1)+1 by omega]
  have F : (Matrix.of (fun i j : Fin (q+1) => thetaMoment t (i.val+j.val))).det =
      wronskian (psi (2*q+1)) (q+1) t := by
    have H : Matrix.of (fun i j : Fin (q+1) => thetaMoment t (i.val+j.val)) =
        psiMomentBlock (q+1) 1 t := by
      ext i j
      simp only [Matrix.of_apply, thetaMoment, psiMomentBlock]
      congr 1
      omega
    rw [H, psiMomentBlock_det, show 1+2*(q+1-1) = 2*q+1 by omega]
  rw [geronimus_scalar_eq_determinant_ratio _ _ _
    (firstInverseColumn_equations _ _ hA) (firstInverseColumn_equations _ _ hB) hd
      (E.symm ▸ hW), F, E, wRatio_eq_signed]

/-- The nonzero denominators of the exact §7 identities follow from RR
at the original integration level, at positive points. The rank is
written as p+1 to keep the first column's zeroth index in range. -/
theorem thetaGeronimus_of_reverseSignRegular {p r : ℕ}
    (hRR : reverseSignRegular (psi (2*(p+1))) r) (hr : p+1+1 < r)
    {t : ℝ} (ht : 0 < t) :
    let q := p+1
    let h := thetaMoment t
    let c := firstInverseColumn h q
    let C := firstInverseColumn h (q+1)
    let d := columnDifference c C
    borderPolynomialCoeffs h q = geronimusCorrection h c C ∧
    |d 0| = |C 0| + |c 0| ∧ d 0 ≠ 0 ∧
    momentPair h 0 d / d 0 =
      (-1 : ℝ)^q * (signedThetaHankel (q+1) (2*q+1) t /
        signedThetaHankel q (2*q+1) t) := by
  dsimp only
  have hRR' : reverseSignRegular (psi (2*(p+1+1))) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have hRRmid : reverseSignRegular (psi (2*(p+1)+1)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  obtain ⟨hc, hcpos⟩ := thetaFirstInverseColumn_zero hRR (by omega) ht
  obtain ⟨hC, hCpos⟩ := thetaFirstInverseColumn_zero hRR' hr ht
  have hop : firstInverseColumn (thetaMoment t) (p+1+1) 0 *
      firstInverseColumn (thetaMoment t) (p+1) 0 < 0 := by
    rw [hC, hc, pow_succ]
    have hs : ((-1 : ℝ)^p)^2 = 1 := by rw [← pow_mul]; simp
    rw [show (-1 : ℝ)^p * -1 *
        (signedThetaHankel (p+1) (2*(p+1+1)) t /
         signedThetaHankel (p+1+1) (2*(p+1+1)) t) *
        ((-1 : ℝ)^p * (signedThetaHankel p (2*(p+1)) t /
          signedThetaHankel (p+1) (2*(p+1)) t)) =
        -(((-1 : ℝ)^p)^2 *
          ((signedThetaHankel (p+1) (2*(p+1+1)) t /
            signedThetaHankel (p+1+1) (2*(p+1+1)) t) *
           (signedThetaHankel p (2*(p+1)) t /
            signedThetaHankel (p+1) (2*(p+1)) t))) by ring, hs, one_mul]
    exact neg_neg_of_pos (mul_pos hCpos hcpos)
  obtain ⟨habs, hd⟩ := abs_columnDifference_zero_of_opposite_signs
    (by omega) _ _ hop
  have hA : (shiftedMomentMatrix (thetaMoment t) (p+1)).det ≠ 0 := by
    rw [thetaShiftedMoment_det]
    exact (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht).ne').2
  have hB : (shiftedMomentMatrix (thetaMoment t) (p+1+1)).det ≠ 0 := by
    rw [thetaShiftedMoment_det]
    exact (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRR' (by omega) hr ht).ne').2
  have hW : wronskian (psi (2*(p+1)+1)) (p+1) t ≠ 0 :=
    (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRRmid (by omega) (by omega) ht).ne').2
  exact ⟨geronimus_identity_of_nonsingular_blocks _ (by omega) hA hB hd, habs, hd,
    thetaGamma_negOne_pow_mul_ratio _ _ hd hA hB hW⟩

#print axioms thetaGeronimus_of_reverseSignRegular
#print axioms thetaFirstInverseColumn_zero
#print axioms thetaGamma_negOne_pow_mul_ratio
end Nuttall.LimitTwo
