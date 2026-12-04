import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept273To275 : MiddleSchurFineGroupData :=
  ⟨273,275,184,39,#[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[⟨15816220597,15843616616,-236366,173803,-238162⟩, ⟨15788966207,15816220600,-242670,106427,-244199⟩, ⟨15761852227,15788966210,-203917,15447,-204878⟩, ⟨15734877456,15761852230,-334916,171018,-337132⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept273To275_coarse_checked :
    ((List.range' 2 (39-1)).filter (fun j => !(([39] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 273 275 j (schurCoarseCache 273)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept273To275_band39_checked : upperExcept273To275.fastBand 39 = true := by native_decide

#print axioms upperExcept273To275_coarse_checked
#print axioms upperExcept273To275_band39_checked
end Nuttall
