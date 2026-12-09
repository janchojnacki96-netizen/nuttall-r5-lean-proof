import Nuttall.CenteredSmallRankGridKernel
import Nuttall.SmallRankCentralGrid

namespace Nuttall

theorem signs_of_centered_smallRank_check {r H Kmax depth : ℕ} (hlo : 9 ≤ r) (hhi : r ≤ 32)
    (hH : 0 < H) (hM : Kmax ≤ 12)
    (hK : checkScalarCutoffIndex (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax = true)
    (hc : centeredSmallRankCheck r H (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax depth = true) :
    signRegularWronskians (2*r) r :=
  SmallRankCentralGrid.signs_of_backend_check (centeredShiftBackend r) true hlo hhi hH hM hK hc

#print axioms signs_of_centered_smallRank_check

end Nuttall
