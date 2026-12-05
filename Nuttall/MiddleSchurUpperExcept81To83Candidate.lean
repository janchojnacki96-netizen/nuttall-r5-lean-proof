import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept81To83 : MiddleSchurFineGroupData :=
  ⟨81,83,152,20,#[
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
    #[⟨11554732681,11630987051,-222296,293771,-224556⟩, ⟨11479958716,11554732684,-305776,301014,-308433⟩, ⟨11406617863,11479958719,-166194,275428,-168128⟩, ⟨11334664921,11406617866,-342665,512403,-346409⟩],
    #[⟨11837026053,11908177889,-260575,-41790,-261533⟩, ⟨11767134572,11837026056,-321102,42126,-322693⟩, ⟨11698466667,11767134575,-278570,-7138,-279759⟩, ⟨11630987048,11698466670,-396333,252339,-399174⟩],
    #[⟨12101865206,12168558657,-154560,78612,-155581⟩, ⟨12036256474,12101865209,-175662,30904,-176567⟩, ⟨11971703370,12036256477,-187211,19993,-188119⟩, ⟨11908177886,11971703373,-365441,172027,-367795⟩],
    #[⟨12351288264,12414052175,-18213,254641,-19408⟩, ⟨12289466810,12351288267,-175234,201579,-176884⟩, ⟨12228564456,12289466813,-176299,291279,-178347⟩, ⟨12168558654,12228564459,-270831,310276,-273376⟩],
    #[⟨12586995136,12646269122,-68168,266565,-69634⟩, ⟨12528546879,12586995139,9691,201098,8852⟩, ⟨12470905354,12528546882,28795,299054,27611⟩, ⟨12414052172,12470905357,-97182,495285,-99776⟩],
    #[⟨12810418623,12866572144,-88600,88210,-89375⟩, ⟨12754993957,12810418626,-82917,152975,-83950⟩, ⟨12700282511,12754993960,-149021,191455,-150512⟩, ⟨12646269119,12700282514,-190585,507125,-193640⟩],
    #[⟨13022777723,13076124303,-106563,128490,-107593⟩, ⟨12970078776,13022777726,-71425,112560,-72231⟩, ⟨12918014461,12970078779,-104315,79715,-105121⟩, ⟨12866572141,12918014464,-267138,257114,-269434⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_coarse_checked :
    ((List.range' 2 (20-1)).filter (fun j => !(([14,15,16,17,18,19,20] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 81 83 j (schurCoarseCache 81)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band14_checked : upperExcept81To83.fastBand 14 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band15_checked : upperExcept81To83.fastBand 15 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band16_checked : upperExcept81To83.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band17_checked : upperExcept81To83.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band18_checked : upperExcept81To83.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band19_checked : upperExcept81To83.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept81To83_band20_checked : upperExcept81To83.fastBand 20 = true := by native_decide

#print axioms upperExcept81To83_coarse_checked
#print axioms upperExcept81To83_band14_checked
#print axioms upperExcept81To83_band15_checked
#print axioms upperExcept81To83_band16_checked
#print axioms upperExcept81To83_band17_checked
#print axioms upperExcept81To83_band18_checked
#print axioms upperExcept81To83_band19_checked
#print axioms upperExcept81To83_band20_checked
end Nuttall
