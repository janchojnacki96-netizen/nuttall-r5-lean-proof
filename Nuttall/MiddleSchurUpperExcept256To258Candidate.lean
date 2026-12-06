import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept256To258 : MiddleSchurFineGroupData :=
  ⟨256,258,182,38,#[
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
    #[⟨15594441011,15623313594,-160960,166251,-162393⟩, ⟨15565727915,15594441014,-160519,197439,-162087⟩, ⟨15537172840,15565727918,-156204,203652,-157780⟩, ⟨15508774342,15537172843,-218288,173022,-220002⟩],
    #[⟨15706762563,15734877459,-136470,-6417,-137040⟩, ⟨15678797840,15706762566,-123845,-14352,-124325⟩, ⟨15650981955,15678797843,-130922,10943,-131544⟩, ⟨15623313591,15650981958,-312508,222129,-314849⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept256To258_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([37,38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 256 258 j (schurCoarseCache 256)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept256To258_band37_checked : upperExcept256To258.fastBand 37 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept256To258_band38_checked : upperExcept256To258.fastBand 38 = true := by native_decide

#print axioms upperExcept256To258_coarse_checked
#print axioms upperExcept256To258_band37_checked
#print axioms upperExcept256To258_band38_checked
end Nuttall
