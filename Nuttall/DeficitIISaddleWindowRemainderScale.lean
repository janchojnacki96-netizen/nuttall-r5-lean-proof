import Nuttall.DeficitIISaddleVerticalErrorFromEndpoints

namespace Nuttall.DeficitII

open Complex

/-- At the physical radius, the cubic Taylor constant costs exactly
three inverse powers of epsilon, not four. -/
theorem d84_saddle_window_remainder_scale
    {B e M A q : ℝ} (hB : 0 < B) (he : 0 < e) :
    (2*((M*(A+B)+B)*e)/(tempoSaddleWindowRadius B e)^2) * q ^ (-1/5 : ℝ)
      = (2048*(M*(A+B)+B)/B^4) * (q ^ (-1/5 : ℝ)/e^3) := by
  unfold tempoSaddleWindowRadius
  field_simp [hB.ne', he.ne'] <;> ring

end Nuttall.DeficitII
