import Nuttall.PointWitnessRank500NegativeReplay

namespace Nuttall

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank500NegativeJet048To063_checked : rank500NegativeJetRange 48 16 = true := by
  native_decide

#print axioms rank500NegativeJet048To063_checked

end Nuttall
