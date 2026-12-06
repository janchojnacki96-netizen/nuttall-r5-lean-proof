import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept285To287 : MiddleSchurFineGroupData :=
  ⟨285,287,185,40,#[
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
    #[],
    #[⟨15922957538,15949670579,-54180,140030,-55031⟩, ⟨15896378270,15922957541,-49691,248715,-50998⟩, ⟨15869931662,15896378273,-122409,229355,-123950⟩, ⟨15843616613,15869931665,-93143,301727,-94872⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept285To287_coarse_checked :
    ((List.range' 2 (40-1)).filter (fun j => !(([40] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 285 287 j (schurCoarseCache 285)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept285To287_band40_checked : upperExcept285To287.fastBand 40 = true := by native_decide

#print axioms upperExcept285To287_coarse_checked
#print axioms upperExcept285To287_band40_checked
end Nuttall
