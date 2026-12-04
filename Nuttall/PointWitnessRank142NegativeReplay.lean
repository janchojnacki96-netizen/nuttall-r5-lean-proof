import Nuttall.PointWitnessNegativeJetIntervalCheck
import Nuttall.PointWitnessRank142OriginData
import Nuttall.WitnessPiInterval
import Nuttall.WitnessExpIntervalLight

namespace Nuttall

open W5

private def rank142JetPrecision : ℤ := (2:ℤ)^6656
private def rank142JetPiRaw : QInterval :=
  witnessPiInterval rank142JetPrecision 1700
private def rank142JetPi : FixedIntInterval :=
  witnessFixedRound rank142JetPrecision rank142JetPiRaw
private def rank142JetExp : FixedIntInterval :=
  witnessFixedRound rank142JetPrecision
    (witnessExpIntervalLight rank142JetPrecision 1000 2
      (-rank142JetPiRaw.hi) (-rank142JetPiRaw.lo))

/-- The arithmetic replay for the forty-four even origin derivatives in
the rank-142 certificate. The independent analytic tail uses N=174. -/
def rank142NegativeReplay : Bool :=
  let D := rank142JetPrecision
  let piI := rank142JetPi
  let q := rank142JetExp
  (List.range 44).all fun j =>
    witnessGridIntervalCheck ((2:ℤ)^5512)
      (centerArithmetic142.coefficients[196+2*j]?.getD 0) ((2:ℤ)^1931)
      (witnessEvenOriginJetFiniteInterval D piI q (2*j) 174)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem rank142NegativeReplay_checked : rank142NegativeReplay = true := by
  native_decide

#print axioms rank142NegativeReplay_checked

end Nuttall
