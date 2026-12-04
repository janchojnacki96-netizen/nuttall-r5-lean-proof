import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept241To243 : MiddleSchurFineGroupData :=
  ⟨241,243,181,37,#[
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
    #[⟨15360578943,15391096647,-150464,153824,-151797⟩, ⟨15330242059,15360578946,-39262,146311,-40075⟩, ⟨15300084212,15330242062,-77037,282533,-78612⟩, ⟨15270103648,15300084215,-106820,315416,-108669⟩],
    #[⟨15479102028,15508774345,-95085,79952,-95852⟩, ⟨15449599377,15479102031,-57537,18775,-57872⟩, ⟨15420264779,15449599380,-79049,84817,-79767⟩, ⟨15391096644,15420264782,-213276,294595,-215500⟩],
    #[⟨15594441011,15623313594,-137783,-25412,-138275⟩, ⟨15565727915,15594441014,-170730,119501,-172001⟩, ⟨15537172840,15565727918,-211201,106651,-212593⟩, ⟨15508774342,15537172843,-167040,167883,-168507⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept241To243_coarse_checked :
    ((List.range' 2 (37-1)).filter (fun j => !(([35,36,37] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 241 243 j (schurCoarseCache 241)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept241To243_band35_checked : upperExcept241To243.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept241To243_band36_checked : upperExcept241To243.fastBand 36 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept241To243_band37_checked : upperExcept241To243.fastBand 37 = true := by native_decide

#print axioms upperExcept241To243_coarse_checked
#print axioms upperExcept241To243_band35_checked
#print axioms upperExcept241To243_band36_checked
#print axioms upperExcept241To243_band37_checked
end Nuttall
