import Nuttall.PhiGeneralJetAction
import Nuttall.PhiRankEightGaussianScaling
import Nuttall.PhiJetSeries

namespace Nuttall

open scoped PowerSeries
open Polynomial

noncomputable section

/-- Scalar removed from each exact theta jet before the rank-uniform normalization. -/
def phiBargmannGeneralScale (t : ℝ) : ℝ :=
  Real.exp t * (Real.pi * Real.exp (4*t)) * Real.exp (-(Real.pi * Real.exp (4*t)))

theorem phiBargmannGeneralScale_pos (t : ℝ) : 0 < phiBargmannGeneralScale t := by
  unfold phiBargmannGeneralScale
  positivity

theorem auxiliaryWeightedSummand_general_scale (P : ℝ[X]) (n : ℕ) (t : ℝ) :
    auxiliaryWeightedSummand P n t =
      phiBargmannGeneralScale t *
        ((n:ℝ)^2 * P.eval ((n:ℝ)^2 * (Real.pi * Real.exp (4*t))) *
          Real.exp (-((n:ℝ)^2-1)*(Real.pi * Real.exp (4*t)))) := by
  unfold auxiliaryWeightedSummand auxiliarySummand auxiliaryCoordinate
    phiBargmannGeneralScale
  rw [show (5:ℝ)*t = t+4*t by ring, Real.exp_add]
  rw [show -(n:ℝ)^2 * Real.pi * Real.exp (4*t) =
    -(Real.pi * Real.exp (4*t)) + (-((n:ℝ)^2-1)*(Real.pi*Real.exp (4*t))) by ring]
  rw [Real.exp_add]
  ring_nf

/-- The diagonal Gaussian rescaling multiplies the all-order jet rows. -/
def phiBargmannGeneralRows (p : ℕ) (X : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun i : Fin p => phiRankEightBasisScale X i.val) *
    phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X)

set_option maxHeartbeats 700000 in
theorem phiBargmannGeneralRows_det_pos (p : ℕ) {X : ℝ} (hX : 0 < X) :
    0 < (phiBargmannGeneralRows p X).det := by
  unfold phiBargmannGeneralRows
  rw [Matrix.det_mul,Matrix.det_diagonal]
  apply mul_pos _ (phiGeneralLogGauge_rows_det_pos p X)
  exact Finset.prod_pos fun i _ => phiRankEightBasisScale_pos hX i.val

#print axioms auxiliaryWeightedSummand_general_scale
#print axioms phiBargmannGeneralRows_det_pos

end
end Nuttall
