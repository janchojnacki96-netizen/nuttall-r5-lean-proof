import Nuttall.PointWitnessRank500NegativeReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500NegativeJet016To031_checked : rank500NegativeJetRange 16 16 = true := by
  native_decide

#print axioms rank500NegativeJet016To031_checked

end Nuttall
