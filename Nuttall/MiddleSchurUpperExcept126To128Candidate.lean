import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept126To128 : MiddleSchurFineGroupData :=
  ⟨126,128,164,26,#[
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
    #[⟨13022777723,13076124303,-137026,257339,-138753⟩, ⟨12970078776,13022777726,-96137,186319,-97374⟩, ⟨12918014461,12970078779,-91064,176074,-92234⟩, ⟨12866572141,12918014464,-279523,276492,-281958⟩],
    #[⟨13225118235,13275926249,-163922,214047,-165577⟩, ⟨13174889134,13225118238,-147355,155497,-148681⟩, ⟨13125228030,13174889137,-12670,198040,-13593⟩, ⟨13076124300,13125228033,-345717,387026,-348926⟩],
    #[⟨13418344150,13466845116,-81979,108688,-82814⟩, ⟨13370363471,13418344153,-78318,108969,-79138⟩, ⟨13322893839,13370363474,-135016,90801,-136005⟩, ⟨13275926246,13322893842,-319601,235499,-322032⟩],
    #[⟨13603242215,13649637268,-57278,133189,-58112⟩, ⟨13557317062,13603242218,-15143,80522,-15562⟩, ⟨13511853926,13557317065,-40608,130553,-41358⟩, ⟨13466845113,13511853929,-294206,277948,-296712⟩],
    #[⟨13780501403,13824966399,-129728,174177,-131059⟩, ⟨13736462704,13780501406,34818,88149,34584⟩, ⟨13692843531,13736462707,-72928,131274,-73823⟩, ⟨13649637265,13692843534,-144756,226454,-146382⟩],
    #[⟨13950728483,13993418080,-263295,127423,-265006⟩, ⟨13908427220,13950728486,-303551,118536,-305400⟩, ⟨13866508434,13908427223,-238157,134842,-239791⟩, ⟨13824966396,13866508437,-332917,324195,-335795⟩],
    #[⟨14114460621,14155511554,-254497,13428,-255671⟩, ⟨14073764775,14114460624,-288009,-65202,-288985⟩, ⟨14033418923,14073764778,-300244,-67229,-301265⟩, ⟨13993418077,14033418926,-468937,53303,-471224⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_coarse_checked :
    ((List.range' 2 (26-1)).filter (fun j => !(([20,21,22,23,24,25,26] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 126 128 j (schurCoarseCache 126)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band20_checked : upperExcept126To128.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band21_checked : upperExcept126To128.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band22_checked : upperExcept126To128.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band23_checked : upperExcept126To128.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band24_checked : upperExcept126To128.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band25_checked : upperExcept126To128.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept126To128_band26_checked : upperExcept126To128.fastBand 26 = true := by native_decide

#print axioms upperExcept126To128_coarse_checked
#print axioms upperExcept126To128_band20_checked
#print axioms upperExcept126To128_band21_checked
#print axioms upperExcept126To128_band22_checked
#print axioms upperExcept126To128_band23_checked
#print axioms upperExcept126To128_band24_checked
#print axioms upperExcept126To128_band25_checked
#print axioms upperExcept126To128_band26_checked
end Nuttall
