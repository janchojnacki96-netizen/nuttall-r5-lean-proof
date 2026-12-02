import Nuttall.SchurFineWindows
import Nuttall.SchurNodeSums
import Nuttall.SchurCoarseReplay

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)

/-- Proposed bounds for the same quarter, in logarithmic units and in
score units. All five values are subjected to independent Lean checks. -/
structure SchurFineCellData where
  logLo : ℕ
  logHi : ℕ
  sampleLo : ℤ
  sampleHi : ℤ
  signedLower : ℤ

def SchurFineCellData.check (c : SchurFineCellData) (R S l K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  let Q : ℕ := 2^46
  let N := 2*rate*l
  (schurFineWindowCheck logScale K p c.logLo c.logHi &&
  schurFineLowerCheck Q l K p rate N
    ((c.sampleLo:ℚ)/D) ((c.sampleHi:ℚ)/D) ((c.signedLower:ℚ)/D)) &&
  schurWindowCheckWithLower R S K c.logLo c.logHi t (some c.signedLower)

/-- Reuse a cheap absolute-diagonal check before evaluating any samples. -/
def SchurFineCellData.mixedCheck (c : SchurFineCellData) (R S l K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  (schurFineWindowCheck logScale K p c.logLo c.logHi &&
    schurCoarseWindowCheck R S K c.logLo c.logHi t) ||
    c.check R S l K p rate t

end Nuttall
