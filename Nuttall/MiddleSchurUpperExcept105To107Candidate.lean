import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept105To107 : MiddleSchurFineGroupData :=
  ⟨105,107,159,24,#[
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
    #[⟨12351288264,12414052175,-116517,318245,-118421⟩, ⟨12289466810,12351288267,-50087,354709,-51860⟩, ⟨12228564456,12289466813,-40866,344630,-42554⟩, ⟨12168558654,12228564459,-170772,330005,-172965⟩],
    #[⟨12586995136,12646269122,-80091,171329,-81192⟩, ⟨12528546879,12586995139,-41131,95129,-41728⟩, ⟨12470905354,12528546882,-84316,169865,-85429⟩, ⟨12414052172,12470905357,-204611,535832,-207853⟩],
    #[⟨12810418623,12866572144,-198463,117069,-199845⟩, ⟨12754993957,12810418626,-120175,105506,-121164⟩, ⟨12700282511,12754993960,-95936,161450,-97063⟩, ⟨12646269119,12700282514,-182167,323016,-184379⟩],
    #[⟨13022777723,13076124303,-152140,47713,-153016⟩, ⟨12970078776,13022777726,-142830,47741,-143665⟩, ⟨12918014461,12970078779,-136284,10163,-136926⟩, ⟨12866572141,12918014464,-391000,339303,-394198⟩],
    #[⟨13225118235,13275926249,-175415,25591,-176296⟩, ⟨13174889134,13225118238,-218200,14756,-219220⟩, ⟨13125228030,13174889137,-121761,39656,-122468⟩, ⟨13076124300,13125228033,-227052,144951,-228681⟩],
    #[⟨13418344150,13466845116,-175836,95558,-177025⟩, ⟨13370363471,13418344153,-214734,134848,-216265⟩, ⟨13322893839,13370363474,-179208,97556,-180420⟩, ⟨13275926246,13322893842,-365324,162646,-367636⟩],
    #[⟨13603242215,13649637268,-56508,125202,-57304⟩, ⟨13557317062,13603242218,10680,118908,10206⟩, ⟨13511853926,13557317065,-121069,167678,-122334⟩, ⟨13466845113,13511853929,-213153,314201,-215462⟩],
    #[⟨13780501403,13824966399,-77957,81449,-78655⟩, ⟨13736462704,13780501406,-148371,132553,-149601⟩, ⟨13692843531,13736462707,-151399,137094,-152663⟩, ⟨13649637265,13692843534,-146801,269530,-148624⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_coarse_checked :
    ((List.range' 2 (24-1)).filter (fun j => !(([17,18,19,20,21,22,23,24] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 105 107 j (schurCoarseCache 105)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band17_checked : upperExcept105To107.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band18_checked : upperExcept105To107.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band19_checked : upperExcept105To107.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band20_checked : upperExcept105To107.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band21_checked : upperExcept105To107.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band22_checked : upperExcept105To107.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band23_checked : upperExcept105To107.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept105To107_band24_checked : upperExcept105To107.fastBand 24 = true := by native_decide

#print axioms upperExcept105To107_coarse_checked
#print axioms upperExcept105To107_band17_checked
#print axioms upperExcept105To107_band18_checked
#print axioms upperExcept105To107_band19_checked
#print axioms upperExcept105To107_band20_checked
#print axioms upperExcept105To107_band21_checked
#print axioms upperExcept105To107_band22_checked
#print axioms upperExcept105To107_band23_checked
#print axioms upperExcept105To107_band24_checked
end Nuttall
