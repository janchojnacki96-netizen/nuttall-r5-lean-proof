import Nuttall.CenteredSmallRankGridTriangularKernel
import Nuttall.CenteredSmallRankReplayKernel

namespace Nuttall

/-- Cache the exact translated polynomial only once per unordered pair. -/
def centeredSmallRankReplayFast (r : ℕ) : Bool :=
  centeredSmallRankCheckTriangular r 128 (smallRankFiniteSliceCutoff r).cutoffHundredths
    (centeredSmallRankLastIndex r) 4

end Nuttall
