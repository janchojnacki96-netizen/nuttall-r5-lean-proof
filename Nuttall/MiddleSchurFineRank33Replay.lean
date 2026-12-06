import Nuttall.MiddleSchurFineRank33Proposals

namespace Nuttall

/-- An arithmetic run must independently verify every active interval,
either by a cheap coarse test or by checked fine quarter cells. -/
def middleSchurFineRank33AllCheck : Bool :=
  let t := schurCoarseCache 33
  (List.range' 2 11).all fun K =>
    schurCoarseCellCheck 33 33 K t ||
      (List.range 4).all fun p => (schurFineRank33ProposedCell K p).mixedCheck 33 33 32 K p 12 t

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem middleSchurFineRank33All_checked : middleSchurFineRank33AllCheck = true := by native_decide

#print axioms middleSchurFineRank33All_checked

end Nuttall
