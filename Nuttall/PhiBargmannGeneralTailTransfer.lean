import Nuttall.PhiBargmannGeneralNormalizedDet
import Nuttall.PhiJetSeries
import Nuttall.SignedKernelCriterion
import W5.DeterminantCongruence

namespace Nuttall

open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section

/-- The absolutely convergent normalized theta tail in the Frobenius norm. -/
theorem phiBargmann_general_tail_summable {p : ℕ} {X : ℝ} (hX : 144 ≤ X) (hp : (p:ℝ) ≤ X) :
    Summable fun k : ℕ => phiRankEightTerm p X (((k:ℝ)+2)^2) := by
  let G (k : ℕ) := phiRankEightGaussianMatrix p X (((k:ℝ)+2)^2)
  have hG (k : ℕ) : ‖G k‖ ≤ 3*Real.exp (-(((k:ℝ)+2)^2/12)*X) := by
    have hq : 4 ≤ ((k:ℝ)+2)^2 := by
      have hk := Nat.cast_nonneg (α:=ℝ) k
      nlinarith only [hk, sq_nonneg (k:ℝ)]
    dsimp [G]
    rw [← phiBargmannRealBlock_eq_gaussianMatrix]
    exact phiBargmannRealBlock_norm_le p hq hp
  have H := (phiBargmann_tailNorm_summable_lt_one hX hp (phiRankEightShift p)
    (phiRankEightShift_mul_transpose p) G hG).1
  exact Summable.of_norm H

/-- Transfer the normalized determinant once the single-term jet identity
is supplied. The remaining hypothesis is an analytic identity, not a sign. -/
theorem phiBargmann_general_wronskian_of_term_congruence {p : ℕ} (t X : ℝ)
    (hX : 144 ≤ X) (hp : (p:ℝ)+2 ≤ X)
    {s : ℝ} (hs : 0 < s) (U : Matrix (Fin p) (Fin p) ℝ) (hU : 0 < U.det)
    (hTerm : ∀ n : ℕ, s • phiRankEightTerm p X ((n:ℝ)^2) =
      U * (Matrix.of fun (a b : Fin p) =>
        auxiliaryWeightedSummand (phiJetPolynomial (a.val+b.val)) n t) * U.transpose) :
    0 < kernelMinorSign p * wronskian W5.Phi p t := by
  let A (n : ℕ) := phiRankEightTerm p X ((n:ℝ)^2)
  let H : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j => iteratedDeriv (i.val+j.val) W5.Phi t
  let E := A 1 + ∑' k : ℕ, phiRankEightTerm p X (((k:ℝ)+2)^2)
  have hTail := phiBargmann_general_tail_summable (p:=p) hX
    (by linarith only [hp] : (p:ℝ) ≤ X)
  have he : s • E = U*H*U.transpose := by
    ext i j
    let f (a b : Fin p) (n : ℕ) :=
      U i a * U j b * auxiliaryWeightedSummand (phiJetPolynomial (a.val+b.val)) n t
    have hf (a b : Fin p) : Summable (f a b) :=
      (auxiliaryWeightedSummand_summable (phiJetPolynomial (a.val+b.val)) t).mul_left _
    have h (n : ℕ) : s * A n i j = ∑ a : Fin p, ∑ b : Fin p, f a b n := by
      have K := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) (hTerm n)
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul] at K
      rw [K,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [f]
      ring
    have hv : Summable (fun n : ℕ => s*A n i j) := by
      simp_rw [h]
      exact summable_sum (fun a _ => summable_sum (fun b _ => hf a b))
    have h0 : A 0 i j = 0 := by
      simp [A,phiRankEightTerm]
    have hEval :
        ((∑' k : ℕ, phiRankEightTerm p X (((k:ℝ)+2)^2)) i j) =
          ∑' k : ℕ, phiRankEightTerm p X (((k:ℝ)+2)^2) i j :=
      (hTail.hasSum.map (Matrix.entryAddMonoidHom ℝ i j) (continuous_id.matrix_elem i j)).tsum_eq.symm
    have ht (k : ℕ) : phiRankEightTerm p X (((k:ℝ)+2)^2) i j = A (k+2) i j := by
      simp only [A,Nat.cast_add,Nat.cast_ofNat]
    have hE : s * E i j = ∑' n : ℕ, s*A n i j := by
      simp only [E, Matrix.add_apply, hEval, ht, mul_add, ← tsum_mul_left]
      rw [← hv.sum_add_tsum_nat_add 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, mul_zero]
    change s * E i j = _
    rw [hE]
    simp_rw [h]
    rw [Summable.tsum_finsetSum (fun a _ => summable_sum (fun b _ => hf a b))]
    have hinner (a : Fin p) :
        (∑' n, ∑ b : Fin p, f a b n) =
          ∑ b : Fin p, U i a*U j b*iteratedDeriv (a.val+b.val) W5.Phi t := by
      rw [Summable.tsum_finsetSum (fun b _ => hf a b)]
      simp only [f,tsum_mul_left,← iteratedDeriv_phi_eq_tsum]
    simp_rw [hinner]
    simp only [H, Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_smul,Fintype.card_fin,W5.det_of_congruence] at hdet
  have hsign : 0 < (E*phiRankEightSign p).det := by
    dsimp [E,A]
    simpa only [Nat.cast_one,one_pow] using phiBargmann_generalNormalized_det_pos hX hp
  have hsg : (phiRankEightSign p).det = kernelMinorSign p := by
    simp only [phiRankEightSign, Matrix.det_diagonal, kernelMinorSign, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  rw [Matrix.det_mul,hsg] at hsign
  have hpositive := mul_pos (pow_pos hs p) hsign
  rw [← mul_assoc,hdet,mul_assoc] at hpositive
  simpa only [H,wronskian,mul_comm] using (mul_pos_iff_of_pos_left (sq_pos_of_pos hU)).mp hpositive

#print axioms phiBargmann_general_wronskian_of_term_congruence

end
end Nuttall
