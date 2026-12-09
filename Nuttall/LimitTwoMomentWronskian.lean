import Nuttall.LimitTwoStrictRR

/-! Identification of the integrated-kernel moments with confluent minors. -/
namespace Nuttall.LimitTwo

open Matrix

/-- The order-p Hankel block starting at integration index s. -/
noncomputable def psiMomentBlock (p s : ℕ) (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => psi (s+i.val+j.val) t

/-- Simultaneous reversal of the jet indices and two diagonal sign
changes convert the jet to a moment matrix without changing its determinant. -/
theorem psiMomentBlock_det (p s : ℕ) (t : ℝ) :
    (psiMomentBlock p s t).det = wronskian (psi (s+2*(p-1))) p t := by
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun i => (-1 : ℝ)^i.val)
  let A := psiMomentBlock p s t
  let B := A.submatrix Fin.revPerm Fin.revPerm
  have E : D * B * D =
      Matrix.of (fun i j : Fin p => (-1 : ℝ)^(i.val+j.val) *
        psi (s+2*(p-1)-(i.val+j.val)) t) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, B, A,
      Matrix.submatrix_apply, psiMomentBlock, pow_add]
    change (-1 : ℝ)^i.val * psi (s+i.rev.val+j.rev.val) t * (-1 : ℝ)^j.val = _
    have hidx : s+i.rev.val+j.rev.val = s+2*(p-1)-(i.val+j.val) := by
      simp only [Fin.rev]
      omega
    rw [hidx]
    ring
  have DD : D*D = 1 := by
    simp only [D, Matrix.diagonal_mul_diagonal, ← pow_add]
    convert Matrix.diagonal_one with i
    rw [show i.val+i.val = 2*i.val by omega, pow_mul]
    norm_num
  have DD' : D.det * D.det = 1 := by rw [← Matrix.det_mul, DD, Matrix.det_one]
  rw [wronskian_psi_eq_det (by omega), ← E, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_submatrix_equiv_self]
  rw [mul_right_comm, DD', one_mul]

#print axioms psiMomentBlock_det
end Nuttall.LimitTwo
