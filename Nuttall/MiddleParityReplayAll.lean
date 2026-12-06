import Nuttall.MiddleParityReplayChunk00
import Nuttall.MiddleParityReplayChunk01
import Nuttall.MiddleParityReplayChunk02
import Nuttall.MiddleParityReplayChunk03
import Nuttall.MiddleParityReplayChunk04
import Nuttall.MiddleParityReplayChunk05
import Nuttall.MiddleParityReplayChunk06
import Nuttall.MiddleParityReplayChunk07
import Nuttall.MiddleParityReplayChunk08
import Nuttall.MiddleParityReplayChunk09
import Nuttall.MiddleParityReplayChunk10
import Nuttall.MiddleParityReplayChunk11
import Nuttall.MiddleParityReplayChunk12
import Nuttall.MiddleParityReplayChunk13
import Nuttall.MiddleParityReplayChunk14
import Nuttall.MiddleParityReplayChunk15
import Nuttall.MiddleParityReplayChunk16
import Nuttall.MiddleParityReplayChunk17
import Nuttall.MiddleParityReplayChunk18
import Nuttall.MiddleParityReplayChunk19
import Nuttall.MiddleParityReplayChunk20
import Nuttall.MiddleParityReplayChunk21
import Mathlib.Tactic.IntervalCases

namespace Nuttall

theorem middleParityRows_all_checked : middleParityRows.all MiddleParityRow.check = true := by
  apply middleParityRows_checked_of_chunks
  intro k hk
  have hk' : k < 22 := List.mem_range.mp hk
  interval_cases k
  · exact middleParityReplayChunk00_checked
  · exact middleParityReplayChunk01_checked
  · exact middleParityReplayChunk02_checked
  · exact middleParityReplayChunk03_checked
  · exact middleParityReplayChunk04_checked
  · exact middleParityReplayChunk05_checked
  · exact middleParityReplayChunk06_checked
  · exact middleParityReplayChunk07_checked
  · exact middleParityReplayChunk08_checked
  · exact middleParityReplayChunk09_checked
  · exact middleParityReplayChunk10_checked
  · exact middleParityReplayChunk11_checked
  · exact middleParityReplayChunk12_checked
  · exact middleParityReplayChunk13_checked
  · exact middleParityReplayChunk14_checked
  · exact middleParityReplayChunk15_checked
  · exact middleParityReplayChunk16_checked
  · exact middleParityReplayChunk17_checked
  · exact middleParityReplayChunk18_checked
  · exact middleParityReplayChunk19_checked
  · exact middleParityReplayChunk20_checked
  · exact middleParityReplayChunk21_checked

#print axioms middleParityRows_all_checked

end Nuttall
