import Nuttall.PhiRankEightMainBlock
import Nuttall.MatrixQuadraticFrobeniusMargin
import Nuttall.MatrixFrobeniusSandwichL2

namespace Nuttall

open scoped Matrix BigOperators

/-- At the manuscript's rank-dependent cutoff, a normalized tail
perturbation of Frobenius norm below one cannot change the determinant
sign of the dominant first square. The actual tail bound is separate. -/
theorem phi_general_normalized_det_of_frobenius_tail {p : ℕ} {X : ℝ}
    (hX : (p:ℝ)+2 ≤ X) (E : Matrix (Fin p) (Fin p) ℝ)
    (hE : Real.sqrt (matrixFrobeniusSq E) < 1) :
    0 < (phiRankEightDominantBlock p X+E).det := by
  apply det_pos_of_quadratic_frobenius_margin _ _ (phiRankEightDominantBlock_quadratic_le p X)
  have he' : (∑ i : Fin p × Fin p, (E i.1 i.2)^2) = matrixFrobeniusSq E := by
    rw [Fintype.sum_prod_type, matrixFrobeniusSq]
    exact Finset.sum_comm
  rw [he']
  linarith only [hE,hX]

#print axioms phi_general_normalized_det_of_frobenius_tail

end Nuttall
