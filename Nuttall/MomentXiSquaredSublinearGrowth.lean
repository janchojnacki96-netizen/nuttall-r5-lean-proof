import Nuttall.MomentXiSquaredCoshMajorant
import Nuttall.MomentXiSublinearGrowth

namespace Nuttall

/-- A radial bound of sublinear exponential order in the squared
variable. It is the entire-function estimate needed before applying
a genus-zero product theorem. -/
theorem norm_xiIntegralSquaredSeries_le_stretched_exp (z : ℂ) :
    ‖xiIntegralSquaredSeries.sum z‖ ≤
      256*Real.exp ((2*Real.sqrt ‖z‖+1)*Real.sqrt (2*Real.sqrt ‖z‖+1)) := by
  exact (norm_xiIntegralSquaredSeries_le_cosh z).trans
    (by simpa only [abs_of_nonneg (Real.sqrt_nonneg ‖z‖)] using
      momentXiPhi_cosh_le_stretched_exp (Real.sqrt ‖z‖))

#print axioms norm_xiIntegralSquaredSeries_le_stretched_exp

end Nuttall
