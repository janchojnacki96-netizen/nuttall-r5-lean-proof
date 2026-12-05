import Nuttall.MomentXiRiemannCoefficients
import Nuttall.MomentSectorNormalizedMinor

namespace Nuttall

open Matrix

/-- Coefficients of the even real-axis expansion of Riemann's xi at 1/2. -/
noncomputable def riemannXiEvenCoefficient (j : ℕ) : ℝ :=
  8 * 4^j * thetaEvenMoment (j : ℤ)

theorem hasSum_riemannXiEvenCoefficient (w : ℝ) :
    HasSum (fun j : ℕ => ((riemannXiEvenCoefficient j * w^(2*j) : ℝ) : ℂ))
      (riemannXiRegularized (1/2+(w:ℂ))) := by
  convert hasSum_riemannXiRegularized_even_moments w using 1
  funext j
  rw [riemannXiEvenCoefficient, thetaEvenMoment,
    if_neg (not_lt.mpr (Int.natCast_nonneg j))]
  simp [mul_div_assoc]

/-- Passing to the genuine xi coefficients changes the shifted minor by a
strictly positive scalar, so both positivity questions are equivalent. -/
theorem riemannXiEvenCoefficient_minor_pos_iff (n r : ℕ) :
    0 < (shiftedToeplitzBlock riemannXiEvenCoefficient n r).det ↔
      0 < thetaMomentDeterminant n r := by
  change 0 < (shiftedToeplitzBlock (fun j => 8*4^j*thetaEvenMoment (j:ℤ)) n r).det ↔ _
  rw [shiftedToeplitzBlock_scaled_moments 8 4 (by norm_num)]
  exact mul_pos_iff_of_pos_left (by positivity)

#print axioms hasSum_riemannXiEvenCoefficient
#print axioms riemannXiEvenCoefficient_minor_pos_iff

end Nuttall
