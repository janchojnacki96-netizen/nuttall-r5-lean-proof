import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept153To155 : MiddleSchurFineGroupData :=
  ⟨153,155,169,29,#[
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
    #[⟨13603242215,13649637268,-129080,200515,-130524⟩, ⟨13557317062,13603242218,-160306,222483,-161982⟩, ⟨13511853926,13557317065,-145919,158693,-147253⟩, ⟨13466845113,13511853929,-273557,185553,-275568⟩],
    #[⟨13780501403,13824966399,-209652,89071,-210960⟩, ⟨13736462704,13780501406,-208187,115578,-209605⟩, ⟨13692843531,13736462707,-161806,133904,-163101⟩, ⟨13649637265,13692843534,-203591,392102,-206200⟩],
    #[⟨13950728483,13993418080,-273771,102362,-275418⟩, ⟨13908427220,13950728486,-247076,95863,-248578⟩, ⟨13866508434,13908427223,-243313,-14098,-244317⟩, ⟨13824966396,13866508437,-346974,281373,-349726⟩],
    #[⟨14114460621,14155511554,-98095,119566,-99048⟩, ⟨14073764775,14114460624,-92579,113692,-93483⟩, ⟨14033418923,14073764778,-113889,63581,-114667⟩, ⟨13993418077,14033418926,-325468,192696,-327737⟩],
    #[⟨14272175637,14311709396,-99625,114399,-100563⟩, ⟨14232967698,14272175640,-77441,130797,-78353⟩, ⟨14194081124,14232967701,-70012,91849,-70721⟩, ⟨14155511551,14194081127,-260102,231968,-262257⟩],
    #[⟨14424300449,14462425467,-23858,150745,-24623⟩, ⟨14386475361,14424300452,-23480,123764,-24125⟩, ⟨14348946290,14386475364,-36840,133240,-37585⟩, ⟨14311709393,14348946293,-139132,251195,-140841⟩],
    #[⟨14571218060,14608031523,59371,191463,58792⟩, ⟨14534681524,14571218063,-17028,214964,-18044⟩, ⟨14498418457,14534681527,-5066,241698,-6147⟩, ⟨14462425464,14498418460,-176280,345460,-178565⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_coarse_checked :
    ((List.range' 2 (29-1)).filter (fun j => !(([23,24,25,26,27,28,29] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 153 155 j (schurCoarseCache 153)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band23_checked : upperExcept153To155.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band24_checked : upperExcept153To155.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band25_checked : upperExcept153To155.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band26_checked : upperExcept153To155.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band27_checked : upperExcept153To155.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band28_checked : upperExcept153To155.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept153To155_band29_checked : upperExcept153To155.fastBand 29 = true := by native_decide

#print axioms upperExcept153To155_coarse_checked
#print axioms upperExcept153To155_band23_checked
#print axioms upperExcept153To155_band24_checked
#print axioms upperExcept153To155_band25_checked
#print axioms upperExcept153To155_band26_checked
#print axioms upperExcept153To155_band27_checked
#print axioms upperExcept153To155_band28_checked
#print axioms upperExcept153To155_band29_checked
end Nuttall
