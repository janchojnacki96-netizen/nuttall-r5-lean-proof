import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept276To278 : MiddleSchurFineGroupData :=
  ⟨276,278,184,39,#[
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
    #[⟨15816220597,15843616616,-214591,21225,-215624⟩, ⟨15788966207,15816220600,-221537,107053,-222976⟩, ⟨15761852227,15788966210,-257483,98765,-259043⟩, ⟨15734877456,15761852230,-161487,138049,-162799⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept276To278_coarse_checked :
    ((List.range' 2 (39-1)).filter (fun j => !(([39] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 276 278 j (schurCoarseCache 276)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept276To278_band39_checked : upperExcept276To278.fastBand 39 = true := by native_decide

#print axioms upperExcept276To278_coarse_checked
#print axioms upperExcept276To278_band39_checked
end Nuttall
