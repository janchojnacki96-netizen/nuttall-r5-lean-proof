import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept262To265 : MiddleSchurFineGroupData :=
  ⟨262,265,183,38,#[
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
    #[⟨15594441011,15623313594,-135723,173472,-137077⟩, ⟨15565727915,15594441014,-105711,162937,-106888⟩, ⟨15537172840,15565727918,-119082,183373,-120407⟩, ⟨15508774342,15537172843,-222298,265446,-224434⟩],
    #[⟨15706762563,15734877459,-136215,104716,-137270⟩, ⟨15678797840,15706762566,-154956,135304,-156227⟩, ⟨15650981955,15678797843,-109994,165771,-111202⟩, ⟨15623313591,15650981958,-226142,224417,-228115⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept262To265_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([37,38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 262 265 j (schurCoarseCache 262)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept262To265_band37_checked : upperExcept262To265.fastBand 37 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept262To265_band38_checked : upperExcept262To265.fastBand 38 = true := by native_decide

#print axioms upperExcept262To265_coarse_checked
#print axioms upperExcept262To265_band37_checked
#print axioms upperExcept262To265_band38_checked
end Nuttall
