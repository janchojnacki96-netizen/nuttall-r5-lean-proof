import Nuttall.LimitTwoMixedSchur
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Inductions

/-! Quasi-definite Hankel moment algebra for the three-term recurrence.
No positive-definite inner product is assumed: adjacent Hankel
orientations give a negative recurrence product in the application. -/
namespace Nuttall.LimitTwo
open Matrix Polynomial
open scoped BigOperators Polynomial

noncomputable def jacobiMoment (u : ℕ → ℝ) (i : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (R := ℝ) (fun j => u (i+j) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))

theorem jacobiMoment_monomial (u : ℕ → ℝ) (i j : ℕ) (a : ℝ) :
    jacobiMoment u i (Polynomial.monomial j a) = u (i+j)*a := by
  unfold jacobiMoment
  simp only [Polynomial.lsum_apply,LinearMap.smul_apply,LinearMap.id_coe,id_eq,smul_eq_mul]
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem jacobiMoment_C_mul_X_pow (u : ℕ → ℝ) (i j : ℕ) (a : ℝ) :
    jacobiMoment u i (Polynomial.C a*Polynomial.X^j) = u (i+j)*a := by
  rw [Polynomial.C_mul_X_pow_eq_monomial,jacobiMoment_monomial]

theorem jacobiMoment_X_pow (u : ℕ → ℝ) (i j : ℕ) :
    jacobiMoment u i (Polynomial.X^j) = u (i+j) := by
  rw [Polynomial.X_pow_eq_monomial,jacobiMoment_monomial,mul_one]

theorem jacobiMoment_X_mul (u : ℕ → ℝ) (i : ℕ) (P : ℝ[X]) :
    jacobiMoment u i (Polynomial.X*P) = jacobiMoment u (i+1) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add,map_add,map_add,hP,hQ]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,
      show (Polynomial.X:ℝ[X])*(Polynomial.C a*Polynomial.X^j) =
        Polynomial.C a*Polynomial.X^(j+1) by rw [pow_succ]; ring,
      jacobiMoment_C_mul_X_pow,jacobiMoment_C_mul_X_pow]
    congr 2
    omega

noncomputable def jacobiMomentHankel (u : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u (i.val+j.val)

noncomputable def jacobiMomentNext (u : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i => u (i.val+n)

noncomputable def jacobiMomentSolution (u : ℕ → ℝ) (n : ℕ) : Fin n → ℝ :=
  (jacobiMomentHankel u n)⁻¹ *ᵥ jacobiMomentNext u n

noncomputable def jacobiMomentMonic (u : ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.X^n-∑ j : Fin n, Polynomial.C (jacobiMomentSolution u n j)*Polynomial.X^j.val

private theorem jacobiMomentSolution_mul (u : ℕ → ℝ) (n : ℕ)
    (h : (jacobiMomentHankel u n).det ≠ 0) :
    jacobiMomentHankel u n *ᵥ jacobiMomentSolution u n=jacobiMomentNext u n := by
  unfold jacobiMomentSolution
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

theorem jacobiMomentMonic_orthogonal (u : ℕ → ℝ) (n : ℕ)
    (h : (jacobiMomentHankel u n).det ≠ 0) (i : Fin n) :
    jacobiMoment u i.val (jacobiMomentMonic u n)=0 := by
  have H := congrFun (jacobiMomentSolution_mul u n h) i
  change (∑ j : Fin n, u (i.val+j.val)*jacobiMomentSolution u n j)=u (i.val+n) at H
  simp only [jacobiMomentMonic,map_sub,map_sum,jacobiMoment_X_pow,jacobiMoment_C_mul_X_pow,H,sub_self]

theorem jacobiMomentMonic_coeff_top (u : ℕ → ℝ) (n : ℕ) :
    (jacobiMomentMonic u n).coeff n=1 := by
  unfold jacobiMomentMonic
  rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,Polynomial.finsetSum_coeff]
  suffices E : ∀ i : Fin n, (Polynomial.C (jacobiMomentSolution u n i)*Polynomial.X^i.val).coeff n=0 by
    simp only [E,Finset.sum_const_zero,sub_zero]
  intro i
  rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,ite_eq_right i.isLt.ne]

theorem jacobiMomentMonic_coeff_succ_last (u : ℕ → ℝ) (n : ℕ) :
    (jacobiMomentMonic u (n+1)).coeff n= -jacobiMomentSolution u (n+1) (Fin.last n) := by
  unfold jacobiMomentMonic
  rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,ite_eq_right (by omega),zero_sub,
    Polynomial.finsetSum_coeff,Fin.sum_univ_castSucc]
  have E (i : Fin n) :
      (Polynomial.C (jacobiMomentSolution u (n+1) i.castSucc)*Polynomial.X^i.castSucc.val).coeff n=0 := by
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Fin.val_castSucc,
      ite_eq_right i.isLt.ne]
  simp only [E,Finset.sum_const_zero,zero_add]
  simp [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Fin.val_last]

theorem jacobiMomentMonic_coeff_above (u : ℕ → ℝ) {n k : ℕ} (h : n < k) :
    (jacobiMomentMonic u n).coeff k=0 := by
  unfold jacobiMomentMonic
  rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,ite_eq_right h.ne',Polynomial.finsetSum_coeff]
  have E (i : Fin n) : (Polynomial.C (jacobiMomentSolution u n i)*Polynomial.X^i.val).coeff k=0 := by
    rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,ite_eq_right (i.isLt.trans h).ne]
  simp only [E,Finset.sum_const_zero,sub_zero]

/-- The first nonzero moment is the exact determinant quotient.
A zero numerator is allowed. -/
theorem jacobiMomentMonic_boundary (u : ℕ → ℝ) (n : ℕ)
    (h : (jacobiMomentHankel u n).det ≠ 0) :
    jacobiMoment u n (jacobiMomentMonic u n) =
      (jacobiMomentHankel u (n+1)).det/(jacobiMomentHankel u n).det := by
  let A := jacobiMomentHankel u n
  let B : Matrix (Fin n) (Fin 1) ℝ := fun i _ => u (i.val+n)
  let C : Matrix (Fin 1) (Fin n) ℝ := fun _ j => u (n+j.val)
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => u (n+n)
  have E : Matrix.fromBlocks A B C D =
      (jacobiMomentHankel u (n+1)).submatrix finSumFinEquiv finSumFinEquiv := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [A,jacobiMomentHankel,finSumFinEquiv]
    · simp [Matrix.fromBlocks,B,jacobiMomentHankel,finSumFinEquiv,Fin.eq_zero j]
    · simp [Matrix.fromBlocks,C,jacobiMomentHankel,finSumFinEquiv,Fin.eq_zero i]
    · simp [Matrix.fromBlocks,D,jacobiMomentHankel,finSumFinEquiv,Fin.eq_zero i,Fin.eq_zero j]
  have H := criticalJet_schur_quotient A B C D h
  rw [E,Matrix.det_submatrix_equiv_self,Matrix.det_fin_one] at H
  rw [← H]
  have HX : (C*A⁻¹*B) 0 0 = ∑ j : Fin n, u (n+j.val)*jacobiMomentSolution u n j := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply]
    rfl
  change _ = D 0 0-(C*A⁻¹*B) 0 0
  simp only [jacobiMomentMonic,map_sub,map_sum,jacobiMoment_X_pow,jacobiMoment_C_mul_X_pow,HX,D]

/-- The first n moments determine a polynomial of degree below n provided
the actual unsigned Hankel determinant is nonzero. -/
theorem jacobiMoment_zero_of_coeff_above (u : ℕ → ℝ) (n : ℕ) (P : ℝ[X])
    (h : (jacobiMomentHankel u n).det ≠ 0) (hd : ∀ k, n ≤ k → P.coeff k=0)
    (hOrth : ∀ i : Fin n, jacobiMoment u i.val P=0) : P=0 := by
  by_cases hP : P=0
  · exact hP
  have hd' : P.natDegree < n := by
    by_contra! H
    exact (Polynomial.leadingCoeff_ne_zero.2 hP) (hd _ H)
  have E : P = ∑ j : Fin n, Polynomial.monomial j.val (P.coeff j.val) := by
    calc
      P = P.sum (fun j a => Polynomial.monomial j a) := (Polynomial.sum_monomial_eq P).symm
      _ = ∑ j ∈ Finset.range n, Polynomial.monomial j (P.coeff j) := P.sum_over_range' (by simp) n hd'
      _ = _ := (Fin.sum_univ_eq_sum_range (fun j => Polynomial.monomial j (P.coeff j)) n).symm
  let v (j : Fin n) := P.coeff j.val
  have hv : jacobiMomentHankel u n *ᵥ v=0 := by
    funext i
    have H := hOrth i
    rw [E,map_sum] at H
    simp only [jacobiMoment_monomial] at H
    exact H
  have hz : v=0 := by
    exact (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))) (hv.trans (Matrix.mulVec_zero _).symm)
  rw [E]
  have H (j : Fin n) : P.coeff j.val=0 := congrFun hz j
  simp only [H,Polynomial.monomial_zero_right,Finset.sum_const_zero]

private theorem jacobiMoment_C_mul (u : ℕ → ℝ) (i : ℕ) (a : ℝ) (P : ℝ[X]) :
    jacobiMoment u i (Polynomial.C a*P)=a*jacobiMoment u i P := by
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

/-- Three-term recurrence with the signed determinant quotient.
Here j=n+1. The largest Hankel block assumed nonzero is n+2;
no determinant beyond that block occurs in the recurrence. -/
theorem jacobiMomentMonic_recurrence (u : ℕ → ℝ) (n : ℕ)
    (h₀ : (jacobiMomentHankel u n).det ≠ 0)
    (h₁ : (jacobiMomentHankel u (n+1)).det ≠ 0)
    (h₂ : (jacobiMomentHankel u (n+2)).det ≠ 0) :
    let A := jacobiMomentMonic u n
    let B := jacobiMomentMonic u (n+1)
    let C := jacobiMomentMonic u (n+2)
    let β := B.coeff n-C.coeff (n+1)
    let γ := (jacobiMomentHankel u (n+2)).det*(jacobiMomentHankel u n).det/
      (jacobiMomentHankel u (n+1)).det^2
    C=(Polynomial.X-Polynomial.C β)*B-Polynomial.C γ*A := by
  intro A B C β γ
  let R := Polynomial.X*B-C-Polynomial.C β*B-Polynomial.C γ*A
  have Hc (k : ℕ) (hk : n+1 ≤ k) : R.coeff k=0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    unfold R
    simp only [Polynomial.coeff_sub,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]
    have hA : A.coeff (k+1)=0 := jacobiMomentMonic_coeff_above u (by omega)
    rw [hA,mul_zero,sub_zero]
    by_cases heq : k=n
    · subst k
      rw [show B.coeff (n+1)=1 from jacobiMomentMonic_coeff_top u _]
      unfold β
      ring
    by_cases heq' : k=n+1
    · subst k
      rw [show B.coeff (n+1)=1 from jacobiMomentMonic_coeff_top u _,
        show C.coeff (n+1+1)=1 from jacobiMomentMonic_coeff_top u _,
        show B.coeff (n+1+1)=0 from jacobiMomentMonic_coeff_above u (by omega)]
      ring
    · rw [show B.coeff k=0 from jacobiMomentMonic_coeff_above u (by omega),
        show C.coeff (k+1)=0 from jacobiMomentMonic_coeff_above u (by omega),
        show B.coeff (k+1)=0 from jacobiMomentMonic_coeff_above u (by omega)]
      ring
  have HO (i : Fin (n+1)) : jacobiMoment u i.val R=0 := by
    have hi := i.isLt
    unfold R
    simp only [map_sub,jacobiMoment_X_mul,jacobiMoment_C_mul]
    have hC : jacobiMoment u i.val C=0 :=
      jacobiMomentMonic_orthogonal u (n+2) h₂ ⟨i.val,by omega⟩
    have hB : jacobiMoment u i.val B=0 := jacobiMomentMonic_orthogonal u (n+1) h₁ i
    rw [hC,hB,mul_zero,sub_zero,sub_zero]
    by_cases hh : i.val < n
    · have hAA : jacobiMoment u i.val A=0 :=
        jacobiMomentMonic_orthogonal u n h₀ ⟨i.val,hh⟩
      have hBB : jacobiMoment u (i.val+1) B=0 :=
        jacobiMomentMonic_orthogonal u (n+1) h₁ ⟨i.val+1,by omega⟩
      rw [hAA,hBB,mul_zero,sub_zero]
    · rw [show i.val=n by omega]
      have HA : jacobiMoment u n A=(jacobiMomentHankel u (n+1)).det/(jacobiMomentHankel u n).det :=
        jacobiMomentMonic_boundary u n h₀
      have HB : jacobiMoment u (n+1) B=(jacobiMomentHankel u (n+2)).det/
          (jacobiMomentHankel u (n+1)).det := jacobiMomentMonic_boundary u (n+1) h₁
      rw [HA,HB]
      unfold γ
      field_simp [h₀,h₁]
      simp
  have HR := jacobiMoment_zero_of_coeff_above u (n+1) R h₁ Hc HO
  calc
    C = (Polynomial.X-Polynomial.C β)*B-Polynomial.C γ*A-R := by unfold R; ring
    _ = _ := by rw [HR,sub_zero]

/-- Initial two polynomials with no boundary convention for gamma. -/
theorem jacobiMomentMonic_zero (u : ℕ → ℝ) : jacobiMomentMonic u 0=1 := by
  simp [jacobiMomentMonic]

theorem jacobiMomentMonic_one (u : ℕ → ℝ) :
    jacobiMomentMonic u 1=Polynomial.X-Polynomial.C (jacobiMomentSolution u 1 0) := by
  simp [jacobiMomentMonic,Fin.sum_univ_one]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.jacobiMomentMonic_orthogonal
#print axioms Nuttall.LimitTwo.jacobiMomentMonic_boundary

#print axioms Nuttall.LimitTwo.jacobiMomentMonic_recurrence
