import Nuttall.CenteredRankSingleChunkMerge
import Nuttall.CenteredRank19SingleOrder19K5
import Nuttall.CenteredRank19Order19K5Cells104To106
import Nuttall.CenteredRank19Order19K5Cells107To109

namespace Nuttall

theorem centeredRank19Order19K5Cells103To109_checked :
    CenteredPure.checkSingleChunk 19 19 114 5 103 7 = true :=
  CenteredPure.checkSingleChunk_of_append
    (CenteredPure.checkSingleChunk_of_append centeredRank19Order19K5Cell103_checked
      centeredRank19Order19K5Cells104To106_checked)
    centeredRank19Order19K5Cells107To109_checked

#print axioms centeredRank19Order19K5Cells103To109_checked

end Nuttall
