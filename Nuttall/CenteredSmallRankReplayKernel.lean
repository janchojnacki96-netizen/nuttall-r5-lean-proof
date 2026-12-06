import Nuttall.CenteredSmallRankGridKernel
import Nuttall.SmallRankFiniteCutoffData

namespace Nuttall

/-- Last active index allowed by each rank's hundredth cutoff. The indices
themselves are verified by the scalar exponential checker. -/
def centeredSmallRankLastIndex (r : ℕ) : ℕ :=
  (#[7,7,8,8,8,9,9,9,9,9,10,10,10,11,11,11,11,11,11,12,12,12][r-11]?).getD 7

/-- This depth is enough for the positive margins observed in the integer
pilot. No sign is inferred from that pilot: the rank-specific callers
must supply a checked Boolean from Lean. -/
def centeredSmallRankReplay (r : ℕ) : Bool :=
  centeredSmallRankCheck r 128 (smallRankFiniteSliceCutoff r).cutoffHundredths
    (centeredSmallRankLastIndex r) 4

end Nuttall
