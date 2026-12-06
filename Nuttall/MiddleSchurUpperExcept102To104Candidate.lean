import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept102To104 : MiddleSchurFineGroupData :=
  ⟨102,104,158,23,#[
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
    #[⟨12351288264,12414052175,-83336,131535,-84277⟩, ⟨12289466810,12351288267,-170873,169253,-172363⟩, ⟨12228564456,12289466813,-235854,213887,-237824⟩, ⟨12168558654,12228564459,-373022,338475,-376138⟩],
    #[⟨12586995136,12646269122,-210753,50234,-211896⟩, ⟨12528546879,12586995139,-190987,127403,-192382⟩, ⟨12470905354,12528546882,-213136,115662,-214576⟩, ⟨12414052172,12470905357,-264009,248667,-266254⟩],
    #[⟨12810418623,12866572144,-190330,43710,-191355⟩, ⟨12754993957,12810418626,-190798,59365,-191894⟩, ⟨12700282511,12754993960,-136011,24985,-136716⟩, ⟨12646269119,12700282514,-403232,215498,-405941⟩],
    #[⟨13022777723,13076124303,-192477,60943,-193587⟩, ⟨12970078776,13022777726,-210415,86981,-211718⟩, ⟨12918014461,12970078779,-157373,-27364,-157943⟩, ⟨12866572141,12918014464,-308367,137257,-310319⟩],
    #[⟨13225118235,13275926249,-2298,118771,-2829⟩, ⟨13174889134,13225118238,-148300,160932,-149654⟩, ⟨13125228030,13174889137,-148487,176309,-149910⟩, ⟨13076124300,13125228033,-335402,189965,-337703⟩],
    #[⟨13418344150,13466845116,-91806,121711,-92741⟩, ⟨13370363471,13418344153,-138189,123259,-139334⟩, ⟨13322893839,13370363474,-52243,170489,-53219⟩, ⟨13275926246,13322893842,-197793,341846,-200156⟩],
    #[⟨13603242215,13649637268,-95050,110621,-95951⟩, ⟨13557317062,13603242218,-152270,81982,-153296⟩, ⟨13511853926,13557317065,-167125,82776,-168220⟩, ⟨13466845113,13511853929,-245840,163300,-247632⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_coarse_checked :
    ((List.range' 2 (23-1)).filter (fun j => !(([17,18,19,20,21,22,23] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 102 104 j (schurCoarseCache 102)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band17_checked : upperExcept102To104.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band18_checked : upperExcept102To104.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band19_checked : upperExcept102To104.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band20_checked : upperExcept102To104.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band21_checked : upperExcept102To104.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band22_checked : upperExcept102To104.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept102To104_band23_checked : upperExcept102To104.fastBand 23 = true := by native_decide

#print axioms upperExcept102To104_coarse_checked
#print axioms upperExcept102To104_band17_checked
#print axioms upperExcept102To104_band18_checked
#print axioms upperExcept102To104_band19_checked
#print axioms upperExcept102To104_band20_checked
#print axioms upperExcept102To104_band21_checked
#print axioms upperExcept102To104_band22_checked
#print axioms upperExcept102To104_band23_checked
end Nuttall
