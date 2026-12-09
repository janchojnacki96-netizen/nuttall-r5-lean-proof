import Nuttall.PointWitnessRank500NegativeJetShortReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500ShortJet086To089_checked : rank500ShortNegativeJetRange 86 4 = true := by
  native_decide

#print axioms rank500ShortJet086To089_checked

end Nuttall
