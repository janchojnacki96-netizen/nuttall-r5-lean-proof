import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept247To249 : MiddleSchurFineGroupData :=
  ⟨247,249,181,37,#[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[⟨15360578943,15391096647,-172982,122266,-174275⟩, ⟨15330242059,15360578946,-173850,147183,-175256⟩, ⟨15300084212,15330242062,-164066,126068,-165337⟩, ⟨15270103648,15300084215,-250428,97574,-251952⟩],
    #[⟨15479102028,15508774345,-63801,161249,-64787⟩, ⟨15449599377,15479102031,-144418,184991,-145861⟩, ⟨15420264779,15449599380,-184977,197451,-186652⟩, ⟨15391096644,15420264782,-150114,230752,-151782⟩],
    #[⟨15594441011,15623313594,-14716,216493,-15729⟩, ⟨15565727915,15594441014,42929,175080,42350⟩, ⟨15537172840,15565727918,21768,123036,21324⟩, ⟨15508774342,15537172843,-100757,282034,-102433⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept247To249_coarse_checked :
    ((List.range' 2 (37-1)).filter (fun j => !(([35,36,37] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 247 249 j (schurCoarseCache 247)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept247To249_band35_checked : upperExcept247To249.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept247To249_band36_checked : upperExcept247To249.fastBand 36 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept247To249_band37_checked : upperExcept247To249.fastBand 37 = true := by native_decide

#print axioms upperExcept247To249_coarse_checked
#print axioms upperExcept247To249_band35_checked
#print axioms upperExcept247To249_band36_checked
#print axioms upperExcept247To249_band37_checked
end Nuttall
