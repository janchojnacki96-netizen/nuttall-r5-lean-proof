import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept171To173 : MiddleSchurFineGroupData :=
  ⟨171,173,172,31,#[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[⟨14114460621,14155511554,-320390,80033,-322144⟩, ⟨14073764775,14114460624,-329609,86774,-331433⟩, ⟨14033418923,14073764778,-271661,34841,-273003⟩, ⟨13993418077,14033418926,-370211,263672,-372987⟩],
    #[⟨14272175637,14311709396,-115253,33980,-115907⟩, ⟨14232967698,14272175640,-180194,81105,-181339⟩, ⟨14194081124,14232967701,-277091,21789,-278400⟩, ⟨14155511551,14194081127,-428872,212850,-431682⟩],
    #[⟨14424300449,14462425467,-60887,215110,-62096⟩, ⟨14386475361,14424300452,-154140,171319,-155565⟩, ⟨14348946290,14386475364,-176674,175907,-178218⟩, ⟨14311709393,14348946293,-216390,191430,-218176⟩],
    #[⟨14571218060,14608031523,-126,143497,-755⟩, ⟨14534681524,14571218063,41899,206446,41178⟩, ⟨14498418457,14534681527,30966,238154,30058⟩, ⟨14462425464,14498418460,-96554,409825,-98772⟩],
    #[⟨14713273389,14748862740,-108093,137658,-109169⟩, ⟨14677940437,14713273392,-63139,165929,-64142⟩, ⟨14642860819,14677940440,30699,112253,30341⟩, ⟨14608031520,14642860822,-90761,334940,-92625⟩],
    #[⟨14850778157,14885222361,-166027,51269,-166979⟩, ⟨14816571964,14850778160,-157800,105862,-158955⟩, ⟨14782601053,14816571967,-168332,132851,-169651⟩, ⟨14748862737,14782601056,-189786,224591,-191601⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_coarse_checked :
    ((List.range' 2 (31-1)).filter (fun j => !(([26,27,28,29,30,31] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 171 173 j (schurCoarseCache 171)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band26_checked : upperExcept171To173.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band27_checked : upperExcept171To173.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band28_checked : upperExcept171To173.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band29_checked : upperExcept171To173.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band30_checked : upperExcept171To173.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept171To173_band31_checked : upperExcept171To173.fastBand 31 = true := by native_decide

#print axioms upperExcept171To173_coarse_checked
#print axioms upperExcept171To173_band26_checked
#print axioms upperExcept171To173_band27_checked
#print axioms upperExcept171To173_band28_checked
#print axioms upperExcept171To173_band29_checked
#print axioms upperExcept171To173_band30_checked
#print axioms upperExcept171To173_band31_checked
end Nuttall
