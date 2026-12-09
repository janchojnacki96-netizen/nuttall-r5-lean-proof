import Nuttall.CenteredRank19Order19K5Prefix
import Nuttall.CenteredRank19Order19K5Cells110To114

namespace Nuttall

/-- All base cells in the K=5 window, for leading order q=19 only. This
is the integer replay and is not a Wronskian sign assertion. -/
theorem centeredRank19Order19K5Numeric_checked :
    CenteredPure.checkSingleChunk 19 19 114 5 103 12 = true :=
  CenteredPure.checkSingleChunk_of_append
    centeredRank19Order19K5Cells103To109_checked
    centeredRank19Order19K5Cells110To114_checked

#print axioms centeredRank19Order19K5Numeric_checked

end Nuttall
