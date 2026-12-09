import Nuttall.PointWitnessRank500NegativeJetShortReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500ShortJet080To081_checked : rank500ShortNegativeJetRange 80 2 = true := by
  native_decide

#print axioms rank500ShortJet080To081_checked

end Nuttall
