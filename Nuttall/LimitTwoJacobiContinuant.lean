import Nuttall.LimitTwoThetaJacobi

/-! Laplace expansion of the actual finite symmetric imaginary
Jacobi matrix, keeping both end signs and all boundary sizes. -/
namespace Nuttall.LimitTwo
open Matrix Complex
open scoped BigOperators

private noncomputable def jacobiContinuantMatrix (q : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if i.val=j.val then z-(β i.val:ℂ)
    else if i.val+1=j.val then -Complex.I*(a j.val:ℂ)
    else if j.val+1=i.val then -Complex.I*(a i.val:ℂ) else 0

private theorem scalar_sub_imaginaryJacobi_eq_continuant (q : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    Matrix.scalar (Fin q) z-imaginaryJacobi (q := q) β a = jacobiContinuantMatrix q β a z := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [jacobiContinuantMatrix,imaginaryJacobi,jacobiRealDiagonal,jacobiOffDiagonal,Matrix.scalar_apply,
      Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  · have h' : i.val ≠ j.val := fun H => h (Fin.ext H)
    simp only [jacobiContinuantMatrix,ite_eq_right h',imaginaryJacobi,jacobiRealDiagonal,jacobiOffDiagonal,
      Matrix.scalar_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_ne _ h,
      Matrix.of_apply,zero_add,zero_sub]
    split <;> (try split) <;> ring

private theorem imaginaryJacobi_eval_eq_continuant (q : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    (imaginaryJacobi (q := q) β a).charpoly.eval z = (jacobiContinuantMatrix q β a z).det := by
  rw [Matrix.eval_charpoly]
  rw [scalar_sub_imaginaryJacobi_eq_continuant]
private theorem continuant_prefix (n : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    (jacobiContinuantMatrix (n+1) β a z).submatrix Fin.castSucc Fin.castSucc =
      jacobiContinuantMatrix n β a z := by
  ext i j
  rfl

/-- The imaginary off-diagonal contributes +a², not -a², to the
monic characteristic-polynomial recurrence. -/
theorem imaginaryJacobi_charpoly_eval_succ_succ (n : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    (imaginaryJacobi (q := n+2) β a).charpoly.eval z =
      (z-(β (n+1):ℂ))*(imaginaryJacobi (q := n+1) β a).charpoly.eval z+
        (a (n+1):ℂ)^2*(imaginaryJacobi (q := n) β a).charpoly.eval z := by
  simp only [imaginaryJacobi_eval_eq_continuant]
  let A := jacobiContinuantMatrix (n+2) β a z
  let L := Fin.last (n+1)
  let M := (Fin.last n).castSucc
  let C := A.submatrix L.succAbove M.succAbove
  have hL : L.val=n+1 := rfl
  have hM : M.val=n := rfl
  have hSing (i : Fin n) : A L i.castSucc.castSucc = 0 := by
    have hi := i.isLt
    simp (disch := omega) [A,jacobiContinuantMatrix,hL,show n+1 ≠ i.val by omega,
      show n+1+1 ≠ i.val by omega,show i.val ≠ n by omega]
  have hAM : A L M=-Complex.I*(a (n+1):ℂ) := by
    simp [A,jacobiContinuantMatrix,hL,hM,show n+1+1≠n by omega]
  have hAL : A L L=z-(β (n+1):ℂ) := by simp [A,jacobiContinuantMatrix,hL]
  have hBottom (i : Fin n) : C i.castSucc (Fin.last n) = 0 := by
    change A (L.succAbove i.castSucc) (M.succAbove (Fin.last n))=0
    rw [show L=Fin.last (n+1) from rfl,Fin.succAbove_last_apply,
      show M=(Fin.last n).castSucc from rfl,Fin.succAbove_castSucc_self,Fin.succ_last]
    have hi := i.isLt
    simp (disch := omega) [A,jacobiContinuantMatrix,show i.val≠n+1 by omega,
      show i.val≠n by omega,show n+1+1≠i.val by omega]
  have hCorner : C (Fin.last n) (Fin.last n)=-Complex.I*(a (n+1):ℂ) := by
    change A (L.succAbove (Fin.last n)) (M.succAbove (Fin.last n))=_
    rw [show L=Fin.last (n+1) from rfl,Fin.succAbove_last_apply,
      show M=(Fin.last n).castSucc from rfl,Fin.succAbove_castSucc_self,Fin.succ_last]
    simp [A,jacobiContinuantMatrix,show n≠n+1 by omega]
  have hSub : C.submatrix Fin.castSucc Fin.castSucc=jacobiContinuantMatrix n β a z := by
    ext i j
    change A (L.succAbove i.castSucc) (M.succAbove j.castSucc)=_
    rw [show L=Fin.last (n+1) from rfl,Fin.succAbove_last_apply,
      show M=(Fin.last n).castSucc from rfl,Fin.succAbove_castSucc_of_lt (Fin.last n) j.castSucc
        (Fin.castSucc_lt_last j)]
    rfl
  have hs (m : ℕ) : (-1:ℂ)^(m+m)=1 := by
    rw [show m+m=2*m by omega,pow_mul]
    norm_num
  have hC : C.det = (-Complex.I*(a (n+1):ℂ))*(jacobiContinuantMatrix n β a z).det := by
    rw [Matrix.det_succ_column C (Fin.last n),Fin.sum_univ_castSucc]
    simp only [hBottom,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,
      Fin.val_last,hs,one_mul,hCorner,Fin.succAbove_last,hSub]
  have hSign : (-1:ℂ)^(n+1+n)=-1 := by
    rw [show n+1+n=(n+n)+1 by omega,pow_succ,hs,one_mul]
  change A.det = _
  rw [Matrix.det_succ_row A L,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [hSing,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  change (-1:ℂ)^(L.val+M.val)*A L M*C.det+
    (-1:ℂ)^(L.val+L.val)*A L L*(A.submatrix L.succAbove L.succAbove).det=_
  rw [hL,hM,hSign,hs,one_mul,hAM,hAL,hC,
    show L=Fin.last (n+1) from rfl, Fin.succAbove_last]
  rw [continuant_prefix]
  calc
    _ = -(Complex.I^2)*(a (n+1):ℂ)^2*(jacobiContinuantMatrix n β a z).det+
          (z-(β (n+1):ℂ))*(jacobiContinuantMatrix (n+1) β a z).det := by ring
    _ = _ := by rw [Complex.I_sq,neg_neg,one_mul,add_comm]

theorem imaginaryJacobi_charpoly_eval_zero (β a : ℕ → ℝ) (z : ℂ) :
    (imaginaryJacobi (q := 0) β a).charpoly.eval z=1 := by simp

theorem imaginaryJacobi_charpoly_eval_one (β a : ℕ → ℝ) (z : ℂ) :
    (imaginaryJacobi (q := 1) β a).charpoly.eval z=z-(β 0:ℂ) := by
  rw [imaginaryJacobi_eval_eq_continuant,Matrix.det_fin_one]
  rfl

/-- The boundary-resolvent entry is the exact quotient of the
leading characteristic polynomial and the full one. -/
theorem imaginaryJacobi_inv_last_eq_charpoly_ratio (n : ℕ) (β a : ℕ → ℝ) (z : ℂ) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := z • 1-imaginaryJacobi (q := n+1) β a
    A⁻¹ (Fin.last n) (Fin.last n) =
      (imaginaryJacobi (q := n) β a).charpoly.eval z /
        (imaginaryJacobi (q := n+1) β a).charpoly.eval z := by
  intro A
  have hS : z • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) = Matrix.scalar (Fin (n+1)) z := by
    rw [Matrix.scalar_apply]
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  have hA : A=jacobiContinuantMatrix (n+1) β a z := by
    unfold A
    rw [hS,scalar_sub_imaginaryJacobi_eq_continuant]
  let i := Fin.last n
  have hUpdate : (A.updateRow i (Pi.single i 1)).det = (jacobiContinuantMatrix n β a z).det := by
    rw [Matrix.det_succ_row _ i, Finset.sum_eq_single i]
    · rw [Matrix.updateRow_self]
      have hP : (-1:ℂ)^(i.val+i.val)=1 := by
        rw [show i.val+i.val=2*i.val by omega,pow_mul]
        norm_num
      simp only [Pi.single_eq_same,hP,one_mul,i,Fin.succAbove_last]
      have hU : (A.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)).submatrix
          Fin.castSucc Fin.castSucc=A.submatrix Fin.castSucc Fin.castSucc := by
        ext j k
        simpa only [Matrix.submatrix_apply] using congrFun (Matrix.updateRow_ne (M := A) (b := Pi.single (Fin.last n) 1) (Fin.castSucc_lt_last j).ne) k.castSucc
      rw [hU,hA,continuant_prefix]
    · intro j _ hj
      rw [Matrix.updateRow_self,Pi.single_eq_of_ne hj]
      ring
    · simp
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  change A.det⁻¹*(A.updateRow i (Pi.single i 1)).det = _
  rw [hUpdate,hA,imaginaryJacobi_eval_eq_continuant,imaginaryJacobi_eval_eq_continuant,div_eq_mul_inv,mul_comm]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.imaginaryJacobi_charpoly_eval_succ_succ

#print axioms Nuttall.LimitTwo.imaginaryJacobi_inv_last_eq_charpoly_ratio
