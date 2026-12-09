import Nuttall.PointWitnessRank500NegativeReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500NegativeJet072To075_checked : rank500NegativeJetRange 72 4 = true := by
  native_decide

#print axioms rank500NegativeJet072To075_checked

end Nuttall
