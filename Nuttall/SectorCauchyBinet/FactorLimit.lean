import Nuttall.SectorCauchyBinet.RectangularPath
import Nuttall.MomentSectorFactorSequence
import Nuttall.SectorToeplitzPrefixCoefficients

namespace Nuttall

open Matrix Filter
open scoped Topology

/-- The nonnegative factor-minor and stationary path arguments only
require coefficientwise convergence of the normalized factor product.
This premise deliberately does not assert that the limiting
coefficients are those of the completed zeta function. -/
theorem sectorRectangular_pos_of_admissible_factor_limit {r m shift : ℕ}
    (hr : 1 ≤ r) (hsize : r+shift ≤ m) (F : ℕ → SectorFactor)
    (hF : ∀ j, (F j).admissible r) (aLimit : ℕ → ℝ)
    (hlim : ∀ j,
      Tendsto (fun k => sectorToeplitzPrefixCoefficients (fun l => (F l).coefficients) k j)
        atTop (𝓝 (aLimit j))) :
    let row (i : Fin r) : Fin m := ⟨i.val,by have := i.isLt; omega⟩
    let col (i : Fin r) : Fin m := ⟨i.val+shift,by have := i.isLt; omega⟩
    0 < ((upperToeplitz m aLimit).submatrix row col).det := by
  let factor := fun j => (F j).coefficients
  have E (k : ℕ) :
      sectorMatrixPrefix (fun j => upperToeplitz m (factor j)) k =
        upperToeplitz m (sectorToeplitzPrefixCoefficients factor k) := by
    induction k with
    | zero =>
      simpa only [sectorMatrixPrefix,sectorToeplitzPrefixCoefficients]
        using (upperToeplitz_delta_eq_one (R:=ℝ) m).symm
    | succ k ih =>
      rw [sectorMatrixPrefix,ih,upperToeplitz_mul,sectorToeplitzPrefixCoefficients]
  exact sectorToeplitzRectangular_pos_of_factor_limit hsize factor
    (sectorToeplitzPrefixCoefficients factor) aLimit (fun j => (F j).coefficients_zero)
    (fun j _ => SectorFactor.coefficients_one_pos hr (hF j))
    (fun j _ _ hrow hcol => SectorFactor.toeplitz_minors hr (hF j) le_rfl hrow hcol)
    E hlim

#print axioms sectorRectangular_pos_of_admissible_factor_limit

end Nuttall
