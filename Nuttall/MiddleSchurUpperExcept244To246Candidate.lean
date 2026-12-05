import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept244To246 : MiddleSchurFineGroupData :=
  ⟨244,246,181,37,#[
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
    #[⟨15360578943,15391096647,-56112,223845,-57338⟩, ⟨15330242059,15360578946,-108011,238749,-109530⟩, ⟨15300084212,15330242062,-83936,257720,-85432⟩, ⟨15270103648,15300084215,-216259,280354,-218434⟩],
    #[⟨15479102028,15508774345,-835,173253,-1598⟩, ⟨15449599377,15479102031,2336,171517,1595⟩, ⟨15420264779,15449599380,-35485,209142,-36557⟩, ⟨15391096644,15420264782,-190552,347851,-192910⟩],
    #[⟨15594441011,15623313594,-106015,112255,-106971⟩, ⟨15565727915,15594441014,-121146,144398,-122309⟩, ⟨15537172840,15565727918,-107087,145395,-108193⟩, ⟨15508774342,15537172843,-101931,231870,-103393⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept244To246_coarse_checked :
    ((List.range' 2 (37-1)).filter (fun j => !(([35,36,37] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 244 246 j (schurCoarseCache 244)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept244To246_band35_checked : upperExcept244To246.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept244To246_band36_checked : upperExcept244To246.fastBand 36 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept244To246_band37_checked : upperExcept244To246.fastBand 37 = true := by native_decide

#print axioms upperExcept244To246_coarse_checked
#print axioms upperExcept244To246_band35_checked
#print axioms upperExcept244To246_band36_checked
#print axioms upperExcept244To246_band37_checked
end Nuttall
