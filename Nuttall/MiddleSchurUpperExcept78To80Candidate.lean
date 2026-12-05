import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept78To80 : MiddleSchurFineGroupData :=
  ⟨78,80,151,20,#[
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
    #[⟨11554732681,11630987051,-217401,64576,-218636⟩, ⟨11479958716,11554732684,-263236,77158,-264727⟩, ⟨11406617863,11479958719,-347218,9236,-348779⟩, ⟨11334664921,11406617866,-461709,41608,-463913⟩],
    #[⟨11837026053,11908177889,-36789,249665,-38044⟩, ⟨11767134572,11837026056,-180466,171078,-182006⟩, ⟨11698466667,11767134575,-149310,189506,-150794⟩, ⟨11630987048,11698466670,-383515,267045,-386364⟩],
    #[⟨12101865206,12168558657,-49660,239703,-50927⟩, ⟨12036256474,12101865209,107149,221086,106650⟩, ⟨11971703370,12036256477,-42313,288880,-43764⟩, ⟨11908177886,11971703373,-267133,364002,-269897⟩],
    #[⟨12351288264,12414052175,-97581,153838,-98682⟩, ⟨12289466810,12351288267,-102008,201375,-103337⟩, ⟨12228564456,12289466813,-141247,269883,-143048⟩, ⟨12168558654,12228564459,-303949,457775,-307285⟩],
    #[⟨12586995136,12646269122,-80967,137487,-81924⟩, ⟨12528546879,12586995139,-100313,54240,-100990⟩, ⟨12470905354,12528546882,-171245,95851,-172415⟩, ⟨12414052172,12470905357,-318457,236837,-320889⟩],
    #[⟨12810418623,12866572144,-49935,138206,-50759⟩, ⟨12754993957,12810418626,-28783,133143,-29492⟩, ⟨12700282511,12754993960,-60262,107929,-60999⟩, ⟨12646269119,12700282514,-297264,228379,-299566⟩],
    #[⟨13022777723,13076124303,-181418,79922,-182563⟩, ⟨12970078776,13022777726,-112950,123077,-113984⟩, ⟨12918014461,12970078779,-127092,128272,-128211⟩, ⟨12866572141,12918014464,-201142,243811,-203091⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_coarse_checked :
    ((List.range' 2 (20-1)).filter (fun j => !(([14,15,16,17,18,19,20] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 78 80 j (schurCoarseCache 78)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band14_checked : upperExcept78To80.fastBand 14 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band15_checked : upperExcept78To80.fastBand 15 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band16_checked : upperExcept78To80.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band17_checked : upperExcept78To80.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band18_checked : upperExcept78To80.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band19_checked : upperExcept78To80.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept78To80_band20_checked : upperExcept78To80.fastBand 20 = true := by native_decide

#print axioms upperExcept78To80_coarse_checked
#print axioms upperExcept78To80_band14_checked
#print axioms upperExcept78To80_band15_checked
#print axioms upperExcept78To80_band16_checked
#print axioms upperExcept78To80_band17_checked
#print axioms upperExcept78To80_band18_checked
#print axioms upperExcept78To80_band19_checked
#print axioms upperExcept78To80_band20_checked
end Nuttall
