import Nuttall.MomentSectorXiBridge
import Nuttall.MomentDeterminantBoundary
import Nuttall.SectorCauchyBinet.FactorLimit

namespace Nuttall

open Filter
open scoped Topology

/-- The constant coefficient of the centered xi expansion is positive. -/
theorem riemannXiEvenCoefficient_zero_pos : 0 < riemannXiEvenCoefficient 0 := by
  simpa [riemannXiEvenCoefficient] using
    mul_pos (by norm_num : (0 : ℝ) < 8) (thetaEvenMoment_pos 0 le_rfl)

/-- Once normalized xi coefficients are identified with the coefficientwise
limit of admissible factors, the sector argument gives the manuscript's
actual moment determinant, without any further determinant hypothesis. -/
theorem thetaMomentDeterminant_pos_of_normalizedXiFactorLimit {n r : ℕ}
    (hr : 1 ≤ r) (F : ℕ → SectorFactor) (hF : ∀ j, (F j).admissible r)
    (hlim : ∀ j,
      Tendsto (fun k => sectorToeplitzPrefixCoefficients (fun l => (F l).coefficients) k j)
        atTop (𝓝 (riemannXiEvenCoefficient j / riemannXiEvenCoefficient 0))) :
    0 < thetaMomentDeterminant n r := by
  have hc : 0 < 8 / riemannXiEvenCoefficient 0 :=
    div_pos (by norm_num) riemannXiEvenCoefficient_zero_pos
  have hs : ∀ j : ℕ,
      riemannXiEvenCoefficient j / riemannXiEvenCoefficient 0 =
        (8 / riemannXiEvenCoefficient 0) * (4 : ℝ)^j * thetaEvenMoment (j : ℤ) := by
    intro j
    rw [show riemannXiEvenCoefficient j = 8 * 4^j * thetaEvenMoment (j : ℤ) from rfl]
    simp only [div_eq_mul_inv]
    ring
  exact thetaMomentDeterminant_pos_of_normalized_section hc (by norm_num : (0:ℝ) < 4)
    (m:=r+n) le_rfl _ hs
    (sectorRectangular_pos_of_admissible_factor_limit hr (m:=r+n) (shift:=n)
      le_rfl F hF _ hlim)

#print axioms riemannXiEvenCoefficient_zero_pos
#print axioms thetaMomentDeterminant_pos_of_normalizedXiFactorLimit

end Nuttall
