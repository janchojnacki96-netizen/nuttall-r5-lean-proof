import Nuttall.SchurColumnBudget
import Nuttall.SchurCouplingLayers
import Nuttall.SchurParityReindex
import Nuttall.ShiftSchurComparisonEstimate

namespace Nuttall

open scoped BigOperators Matrix

private def schurSameOther_toFin (l : ℕ) : SchurSameOther l ↪ Fin l where
  toFun i := i.val.castLT (by
    have H := i.val.isLt
    have h := i.property.2
    have hh : i.val.val ≠ l := fun e => h (Fin.ext e)
    omega)
  inj' i j h := Subtype.ext (Fin.ext (congrArg (fun x : Fin l => x.val) h))

private theorem schurSameOther_castSucc (l : ℕ) (i : SchurSameOther l) :
    (schurSameOther_toFin l i).castSucc = i.val := by
  exact Fin.ext rfl

/-- Linear decomposition into the first mode and the sum of remaining modes. -/
theorem shiftSchurComparison_eq_sum (M k K : ℕ) (u : ℝ) :
    shiftSchurComparison M k K u =
      realMatrixSymmetricPart (correctedShiftCore M k u 0 * shiftSignMatrix k) +
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ •
        realMatrixSymmetricPart (shiftCore M k (thetaKnot n/u) * shiftSignMatrix k) := by
  unfold shiftSchurComparison
  rw [Matrix.add_mul,realMatrixSymmetricPart_add,Finset.sum_mul]
  congr 1
  let I := Finset.Icc 2 K
  let f (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • (shiftCore M k (thetaKnot n/u)*shiftSignMatrix k)
  simp_rw [Matrix.smul_mul]
  change realMatrixSymmetricPart (∑ n ∈ I, f n) =
    ∑ n ∈ I, (Real.sqrt (n:ℝ))⁻¹ •
      realMatrixSymmetricPart (shiftCore M k (thetaKnot n/u)*shiftSignMatrix k)
  have he (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
      realMatrixSymmetricPart A i j = (A i j + A j i)/2 := by
    simp [realMatrixSymmetricPart,div_eq_inv_mul]
  ext i j
  simp only [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,f]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The actual comparison coupling obeys the sum of individual mode
bounds and the independent analytic first-mode bound. -/
theorem dotProduct_shiftSchurComparison_col_le {l K : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (B : ℕ → ℝ) (hB : ∀ n ∈ Finset.Icc 2 K, 0 ≤ B n)
    (hV : ∀ n ∈ Finset.Icc 2 K,
      (∑ i : Fin l, (shiftCoreSchurColumn l (thetaKnot n/u) i)^2) ≤ (B n)^2) :
    let b := fun i : SchurSameOther l => shiftSchurComparison (2*l) (l+1) K u i.val (Fin.last l)
    let g₀ := (u/((2:ℝ)*l+1))*Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32))
    b ⬝ᵥ b ≤ (g₀+∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹*B n)^2 := by
  let G (i : Fin l) := realMatrixSymmetricPart
    (correctedShiftCore (2*l) (l+1) u 0*shiftSignMatrix (l+1)) (Fin.last l) i.castSucc
  let w (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  let e := schurSameOther_toFin l
  let g₀ := (u/((2:ℝ)*l+1))*Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32))
  have hg₀ : 0 ≤ g₀ := by dsimp [g₀]; positivity
  have hG : (∑ i : SchurSameOther l, (G (e i))^2) ≤ g₀^2 := by
    refine (sum_sq_schur_restrict e G).trans ((sum_firstCorrectedShift_last_off_sq_le l u).trans_eq ?_)
    dsimp [g₀]
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have he (i : SchurSameOther l) :
      shiftSchurComparison (2*l) (l+1) K u i.val (Fin.last l) =
        G (e i) + ∑ n ∈ Finset.Icc 2 K, w n*shiftCoreSchurColumn l (thetaKnot n/u) (e i) := by
    rw [shiftSchurComparison_eq_sum]
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    congr 1
    · simp only [G,e,schurSameOther_castSucc]
      simp only [realMatrixSymmetricPart,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply]
      ring
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [w]
      congr 1
      rw [realMatrixSymmetricPart_shiftCore_parity,shiftCoreSchurColumn]
      have hp := i.property.1
      have hh : (i.val.val < l) := (e i).isLt
      have hpar : (l-(e i).val)%2 = 0 := by
        change (l-i.val.val)%2 = 0
        omega
      have hEven : Even i.val.val ↔ Even (Fin.last l).val := by
        simp only [Nat.even_iff,Fin.val_last,hp]
      simp [hpar,hEven,e,schurSameOther_castSucc,shiftSignMatrix, Matrix.mul_diagonal]
  simp only [dotProduct,← pow_two,he]
  exact sum_sq_weighted_schur_columns _ (fun i => G (e i))
    (fun n i => shiftCoreSchurColumn l (thetaKnot n/u) (e i)) w B hg₀ hG
    (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) hB
    (fun n hn => (sum_sq_schur_restrict e _).trans (hV n hn))

#print axioms shiftSchurComparison_eq_sum
#print axioms dotProduct_shiftSchurComparison_col_le

end Nuttall
