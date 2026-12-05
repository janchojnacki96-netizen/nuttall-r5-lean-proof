import Nuttall.PhiFormalBivariateJetCongruence
import Nuttall.PhiBargmannGeneralJetScaling
import Nuttall.PhiBargmannGeneralTailTransfer
import Nuttall.PhiRankEightTermScaling
import Nuttall.PhiCompactTransfer

namespace Nuttall

open scoped PowerSeries BigOperators
noncomputable section

/-- The actual weighted theta jet and its normalized Gaussian agree termwise. -/
theorem phiBargmann_general_term_congruence (p : ℕ) (n : ℕ) (t : ℝ) :
    phiBargmannGeneralScale t • phiRankEightTerm p (phiThetaCoordinate t) ((n:ℝ)^2) =
      let U := phiBargmannGeneralRows p (phiThetaCoordinate t)
      U * (Matrix.of fun (a b : Fin p) =>
        auxiliaryWeightedSummand (phiJetPolynomial (a.val+b.val)) n t) * U.transpose := by
  let X := phiThetaCoordinate t
  let q := ((n:ℝ)^2)
  let A := phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X)
  let D (i : Fin p) := phiRankEightBasisScale X i.val
  let w (P : Polynomial ℝ) := auxiliaryWeightedSummand P n t
  let e := Real.exp (-(q-1)*X)
  let S := phiBargmannGeneralScale t
  have hX : 0 < X := by unfold X phiThetaCoordinate; positivity
  have H (P : Polynomial ℝ) : w P = S*(q*P.eval (q*X)*e) := by
    exact auxiliaryWeightedSummand_general_scale P n t
  let U := Matrix.diagonal D*A
  have hd (a b : Fin p) : U a b = D a * A a b := by
    exact Matrix.diagonal_mul D A a b
  ext i j
  change S * phiRankEightTerm p X q i j =
      (U * (Matrix.of fun (a b : Fin p) =>
        w (phiJetPolynomial (a.val+b.val))) * U.transpose) i j
  rw [phiRankEightTerm_eq_scaled_compact p hX q i j,phiFormal_compactPolynomial_rows X q i j]
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.of_apply,hd,Finset.sum_mul,Finset.mul_sum,H]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [A,D,e]
  ring

/-- Rank-uniform analytic positivity in the Gaussian-dominated tail. -/
theorem phiBargmann_general_wronskian {p : ℕ} (t : ℝ)
    (hX : 144 ≤ phiThetaCoordinate t) (hp : (p:ℝ)+2 ≤ phiThetaCoordinate t) :
    0 < kernelMinorSign p * wronskian W5.Phi p t := by
  have hx : 0 < phiThetaCoordinate t := lt_of_lt_of_le (by norm_num) hX
  exact phiBargmann_general_wronskian_of_term_congruence (p := p) t (phiThetaCoordinate t)
    hX hp (phiBargmannGeneralScale_pos t) (phiBargmannGeneralRows p (phiThetaCoordinate t))
    (phiBargmannGeneralRows_det_pos p hx) (fun n => phiBargmann_general_term_congruence p n t)

#print axioms phiBargmann_general_wronskian

end
end Nuttall
