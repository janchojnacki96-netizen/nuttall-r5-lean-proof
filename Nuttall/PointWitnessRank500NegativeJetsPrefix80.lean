import Nuttall.PointWitnessRank500NegativeJet000To015
import Nuttall.PointWitnessRank500NegativeJet016To031
import Nuttall.PointWitnessRank500NegativeJet032To047
import Nuttall.PointWitnessRank500NegativeJet048To063
import Nuttall.PointWitnessRank500NegativeJet064To079

namespace Nuttall

/-- All of the already verified initial derivative entries, in one
statement that the independent short replay can extend. -/
theorem rank500NegativeJetsPrefix80_checked : rank500NegativeJetRange 0 80 = true := by
  have h016 := rank500NegativeJet000To015_checked
  have h032 := rank500NegativeJetRange_append 0 16 16 h016 rank500NegativeJet016To031_checked
  have h048 := rank500NegativeJetRange_append 0 32 16 h032 rank500NegativeJet032To047_checked
  have h064 := rank500NegativeJetRange_append 0 48 16 h048 rank500NegativeJet048To063_checked
  exact rank500NegativeJetRange_append 0 64 16 h064 rank500NegativeJet064To079_checked

#print axioms rank500NegativeJetsPrefix80_checked

end Nuttall
