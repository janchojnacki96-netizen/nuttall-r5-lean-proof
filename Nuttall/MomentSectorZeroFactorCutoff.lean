import Nuttall.MomentSectorZeroFactor
import Nuttall.MomentSectorAngleReduction

namespace Nuttall

/-- At the verified-height cutoff and above, the symmetric zero-free
inequalities imply the sector condition for this pair of factors.
The inequalities are explicit inputs about the real part `β`. -/
theorem sectorZeroPairFactor_admissible_of_zero_free {R : ℕ}
    (hR : R ≤ 9561277002984) {β γ : ℝ} (hγ : 3000175332800 ≤ γ)
    (hlo : 1/(((612:ℝ)/125)*Real.log γ) ≤ β)
    (hhi : β ≤ 1-1/(((612:ℝ)/125)*Real.log γ)) :
    (sectorZeroPairFactor (β-1/2) γ).admissible R :=
  sectorZeroPairFactor_admissible R
    ((by norm_num : (0:ℝ) < 3000175332800).trans_le hγ)
    (momentSector_angle_reduction R hR hγ hlo hhi)

#print axioms sectorZeroPairFactor_admissible_of_zero_free

end Nuttall
