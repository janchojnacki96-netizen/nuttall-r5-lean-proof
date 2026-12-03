import Nuttall.PointWitnessIndependentReplay
import Nuttall.PointWitnessPositiveCenters142
import Nuttall.PointWitnessPositiveCenters500

namespace Nuttall

open PointWitnessArithmeticData

/-- Store the integer midpoint proposed by the independent replay
relative to the existing center, to avoid duplicating thousands of bits
per entry. Verification that a rounded FFT generates these values is
a separate claim. -/
def replayFromCenterDrifts (d : PointWitnessArithmeticData) (extra m : ℕ)
    (offsets drifts : Array ℤ) : Array ℤ :=
  (List.range m |>.map fun j =>
    d.positiveCenterUnits extra j (offsets[j]?.getD 0)/(2^extra:ℤ)+drifts[j]?.getD 0).toArray

private def witness142ReplayDriftInput : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-independent-replay-drifts-r142-m196.txt"

private def witness500ReplayDriftInput : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-independent-replay-drifts-r500-m767.txt"

private def witness142ReplayDrifts := readPositiveCenterOffsets witness142ReplayDriftInput
private def witness500ReplayDrifts := readPositiveCenterOffsets witness500ReplayDriftInput

def witness142IndependentReplay : Array ℤ :=
  replayFromCenterDrifts centerArithmetic142 512 196 witness142PositiveCenterOffsets witness142ReplayDrifts

def witness500IndependentReplay : Array ℤ :=
  replayFromCenterDrifts arithmeticWitness500Dyadic 512 767 witness500PositiveCenterOffsets witness500ReplayDrifts

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness142_independent_replay_checked :
    witness142ReplayDrifts.size = 196 ∧
      centerArithmetic142.checkPositiveCenterReplay 512 196 (2^576)
        witness142PositiveCenterOffsets witness142IndependentReplay = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness500_independent_replay_checked :
    witness500ReplayDrifts.size = 767 ∧
      arithmeticWitness500Dyadic.checkPositiveCenterReplay 512 767 (2^576)
        witness500PositiveCenterOffsets witness500IndependentReplay = true := by native_decide

#print axioms witness142_independent_replay_checked
#print axioms witness500_independent_replay_checked

end Nuttall
