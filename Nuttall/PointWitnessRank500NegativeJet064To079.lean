import Nuttall.PointWitnessRank500NegativeJet064To067
import Nuttall.PointWitnessRank500NegativeJet068To071
import Nuttall.PointWitnessRank500NegativeJet072To075
import Nuttall.PointWitnessRank500NegativeJet076To079

namespace Nuttall

/-- Concatenate four independently checked native windows so an
interrupted replay does not repeat all sixteen entries. -/
theorem rank500NegativeJet064To079_checked : rank500NegativeJetRange 64 16 = true := by
  have H8 := rank500NegativeJetRange_append 64 4 4
    rank500NegativeJet064To067_checked rank500NegativeJet068To071_checked
  have H12 := rank500NegativeJetRange_append 64 8 4 H8 rank500NegativeJet072To075_checked
  exact rank500NegativeJetRange_append 64 12 4 H12 rank500NegativeJet076To079_checked

#print axioms rank500NegativeJet064To079_checked

end Nuttall
