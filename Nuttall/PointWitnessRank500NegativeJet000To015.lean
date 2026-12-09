import Nuttall.PointWitnessRank500NegativeReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500NegativeJet000To015_checked : rank500NegativeJetRange 0 16 = true := by
  native_decide

#print axioms rank500NegativeJet000To015_checked

end Nuttall
