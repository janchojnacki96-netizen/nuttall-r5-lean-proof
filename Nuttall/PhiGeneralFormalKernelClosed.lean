import Nuttall.PhiGeneralFormalODE

namespace Nuttall

open scoped PowerSeries
open PowerSeries

/-- The formal derivative combination defining Φ is the same
linear polynomial times the auxiliary exponential weight. -/
theorem phiFormalKernel_closed (x : ℝ) :
    -((d⁄dX (phiFormalWeight x)+phiFormalWeight x) * PowerSeries.C (1/2:ℝ)) =
      (PowerSeries.C (2:ℝ)*phiFormalCoordinate x - PowerSeries.C (3:ℝ))*phiFormalWeight x := by
  rw [phiFormalWeight_derivative]
  have h₄ : PowerSeries.C (4:ℝ)*PowerSeries.C (1/2:ℝ) = PowerSeries.C 2 := by
    rw [← map_mul]
    norm_num
  have h₆ : (PowerSeries.C (5:ℝ)+1)*PowerSeries.C (1/2:ℝ) = PowerSeries.C 3 := by
    rw [← map_one (PowerSeries.C : ℝ →+* ℝ⟦X⟧),← map_add,← map_mul]
    norm_num
  calc
    _ = (PowerSeries.C (4:ℝ)*PowerSeries.C (1/2:ℝ)*phiFormalCoordinate x -
        (PowerSeries.C (5:ℝ)+1)*PowerSeries.C (1/2:ℝ))*phiFormalWeight x := by ring
    _ = _ := by rw [h₄,h₆]

#print axioms phiFormalKernel_closed

end Nuttall
