import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept259To261 : MiddleSchurFineGroupData :=
  ⟨259,261,183,38,#[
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
    #[⟨15594441011,15623313594,-156291,72613,-157294⟩, ⟨15565727915,15594441014,-153956,77958,-154972⟩, ⟨15537172840,15565727918,-129813,91549,-130783⟩, ⟨15508774342,15537172843,-199272,297801,-201449⟩],
    #[⟨15706762563,15734877459,-21702,103412,-22250⟩, ⟨15678797840,15706762566,-121685,112826,-122712⟩, ⟨15650981955,15678797843,-193948,213159,-195731⟩, ⟨15623313591,15650981958,-296724,241925,-299083⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept259To261_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([37,38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 259 261 j (schurCoarseCache 259)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept259To261_band37_checked : upperExcept259To261.fastBand 37 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept259To261_band38_checked : upperExcept259To261.fastBand 38 = true := by native_decide

#print axioms upperExcept259To261_coarse_checked
#print axioms upperExcept259To261_band37_checked
#print axioms upperExcept259To261_band38_checked
end Nuttall
