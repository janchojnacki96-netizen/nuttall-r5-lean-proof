import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept266To268 : MiddleSchurFineGroupData :=
  ⟨266,268,183,38,#[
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
    #[⟨15706762563,15734877459,-118750,122759,-119808⟩, ⟨15678797840,15706762566,-148025,165514,-149398⟩, ⟨15650981955,15678797843,-104165,267686,-105794⟩, ⟨15623313591,15650981958,-203048,370117,-205558⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept266To268_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 266 268 j (schurCoarseCache 266)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept266To268_band38_checked : upperExcept266To268.fastBand 38 = true := by native_decide

#print axioms upperExcept266To268_coarse_checked
#print axioms upperExcept266To268_band38_checked
end Nuttall
