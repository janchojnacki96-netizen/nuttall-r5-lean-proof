import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept99To101 : MiddleSchurFineGroupData :=
  ⟨99,101,157,23,#[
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
    #[⟨12101865206,12168558657,-235418,149024,-237102⟩, ⟨12036256474,12101865209,-197714,181875,-199376⟩, ⟨11971703370,12036256477,-185923,116876,-187249⟩, ⟨11908177886,11971703373,-223760,356802,-226302⟩],
    #[⟨12351288264,12414052175,-191404,74594,-192569⟩, ⟨12289466810,12351288267,-135568,-60994,-135895⟩, ⟨12228564456,12289466813,-218857,209677,-220734⟩, ⟨12168558654,12228564459,-346329,286527,-349100⟩],
    #[⟨12586995136,12646269122,-132010,4913,-132610⟩, ⟨12528546879,12586995139,-146505,28440,-147271⟩, ⟨12470905354,12528546882,-147303,45912,-148149⟩, ⟨12414052172,12470905357,-401850,320459,-405013⟩],
    #[⟨12810418623,12866572144,-81418,173005,-82532⟩, ⟨12754993957,12810418626,-180793,131176,-182159⟩, ⟨12700282511,12754993960,-163401,122088,-164651⟩, ⟨12646269119,12700282514,-323420,219746,-325799⟩],
    #[⟨13022777723,13076124303,-111933,138625,-113031⟩, ⟨12970078776,13022777726,-115341,157845,-116538⟩, ⟨12918014461,12970078779,-23752,167096,-24588⟩, ⟨12866572141,12918014464,-158966,340347,-161153⟩],
    #[⟨13225118235,13275926249,-99513,67580,-100245⟩, ⟨13174889134,13225118238,-161520,87469,-162611⟩, ⟨13125228030,13174889137,-128277,51183,-129063⟩, ⟨13076124300,13125228033,-250812,351824,-253451⟩],
    #[⟨13418344150,13466845116,-5885,204450,-6806⟩, ⟨13370363471,13418344153,-118477,188714,-119822⟩, ⟨13322893839,13370363474,-156842,226896,-158523⟩, ⟨13275926246,13322893842,-224990,275560,-227182⟩],
    #[⟨13603242215,13649637268,27339,209694,26540⟩, ⟨13557317062,13603242218,33031,217855,32221⟩, ⟨13511853926,13557317065,62989,216116,62318⟩, ⟨13466845113,13511853929,-89270,371170,-91286⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_coarse_checked :
    ((List.range' 2 (23-1)).filter (fun j => !(([16,17,18,19,20,21,22,23] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 99 101 j (schurCoarseCache 99)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band16_checked : upperExcept99To101.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band17_checked : upperExcept99To101.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band18_checked : upperExcept99To101.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band19_checked : upperExcept99To101.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band20_checked : upperExcept99To101.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band21_checked : upperExcept99To101.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band22_checked : upperExcept99To101.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept99To101_band23_checked : upperExcept99To101.fastBand 23 = true := by native_decide

#print axioms upperExcept99To101_coarse_checked
#print axioms upperExcept99To101_band16_checked
#print axioms upperExcept99To101_band17_checked
#print axioms upperExcept99To101_band18_checked
#print axioms upperExcept99To101_band19_checked
#print axioms upperExcept99To101_band20_checked
#print axioms upperExcept99To101_band21_checked
#print axioms upperExcept99To101_band22_checked
#print axioms upperExcept99To101_band23_checked
end Nuttall
