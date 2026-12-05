import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept250To252 : MiddleSchurFineGroupData :=
  ⟨250,252,182,38,#[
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
    #[⟨15479102028,15508774345,-159065,63682,-160041⟩, ⟨15449599377,15479102031,-263397,91672,-264952⟩, ⟨15420264779,15449599380,-252374,138836,-254087⟩, ⟨15391096644,15420264782,-381162,98742,-383264⟩],
    #[⟨15594441011,15623313594,-49567,133840,-50371⟩, ⟨15565727915,15594441014,-121870,62023,-122676⟩, ⟨15537172840,15565727918,-127401,76589,-128295⟩, ⟨15508774342,15537172843,-289168,154137,-291109⟩],
    #[⟨15706762563,15734877459,-56992,182476,-58041⟩, ⟨15678797840,15706762566,-41039,212766,-42151⟩, ⟨15650981955,15678797843,-26759,119763,-27401⟩, ⟨15623313591,15650981958,-199871,192901,-201591⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept250To252_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([36,37,38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 250 252 j (schurCoarseCache 250)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept250To252_band36_checked : upperExcept250To252.fastBand 36 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept250To252_band37_checked : upperExcept250To252.fastBand 37 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept250To252_band38_checked : upperExcept250To252.fastBand 38 = true := by native_decide

#print axioms upperExcept250To252_coarse_checked
#print axioms upperExcept250To252_band36_checked
#print axioms upperExcept250To252_band37_checked
#print axioms upperExcept250To252_band38_checked
end Nuttall
