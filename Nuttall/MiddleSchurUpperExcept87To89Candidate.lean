import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept87To89 : MiddleSchurFineGroupData :=
  ⟨87,89,154,21,#[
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
    #[⟨11837026053,11908177889,-122603,148089,-123789⟩, ⟨11767134572,11837026056,-143276,198625,-144773⟩, ⟨11698466667,11767134575,-149875,218563,-151489⟩, ⟨11630987048,11698466670,-232082,465646,-235137⟩],
    #[⟨12101865206,12168558657,-11105,219174,-12114⟩, ⟨12036256474,12101865209,-59190,306047,-60790⟩, ⟨11971703370,12036256477,-75661,277986,-77210⟩, ⟨11908177886,11971703373,-246782,346726,-249381⟩],
    #[⟨12351288264,12414052175,-168263,15044,-169066⟩, ⟨12289466810,12351288267,-167586,244957,-169393⟩, ⟨12228564456,12289466813,-215189,236894,-217169⟩, ⟨12168558654,12228564459,-186613,419822,-189269⟩],
    #[⟨12586995136,12646269122,-155731,-74928,-156085⟩, ⟨12528546879,12586995139,-204399,-33707,-205147⟩, ⟨12470905354,12528546882,-214141,-12157,-215026⟩, ⟨12414052172,12470905357,-360173,226399,-362742⟩],
    #[⟨12810418623,12866572144,-213562,-3037,-214484⟩, ⟨12754993957,12810418626,-186179,-81437,-186638⟩, ⟨12700282511,12754993960,-233520,-10736,-234496⟩, ⟨12646269119,12700282514,-315699,89264,-317473⟩],
    #[⟨13022777723,13076124303,-194441,201021,-196173⟩, ⟨12970078776,13022777726,-188423,129847,-189817⟩, ⟨12918014461,12970078779,-225489,109295,-226955⟩, ⟨12866572141,12918014464,-434665,231432,-437582⟩],
    #[⟨13225118235,13275926249,8925,248419,7876⟩, ⟨13174889134,13225118238,-10492,237539,-11578⟩, ⟨13125228030,13174889137,-170874,219414,-172583⟩, ⟨13076124300,13125228033,-253940,429839,-256934⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_coarse_checked :
    ((List.range' 2 (21-1)).filter (fun j => !(([15,16,17,18,19,20,21] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 87 89 j (schurCoarseCache 87)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band15_checked : upperExcept87To89.fastBand 15 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band16_checked : upperExcept87To89.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band17_checked : upperExcept87To89.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band18_checked : upperExcept87To89.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band19_checked : upperExcept87To89.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band20_checked : upperExcept87To89.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept87To89_band21_checked : upperExcept87To89.fastBand 21 = true := by native_decide

#print axioms upperExcept87To89_coarse_checked
#print axioms upperExcept87To89_band15_checked
#print axioms upperExcept87To89_band16_checked
#print axioms upperExcept87To89_band17_checked
#print axioms upperExcept87To89_band18_checked
#print axioms upperExcept87To89_band19_checked
#print axioms upperExcept87To89_band20_checked
#print axioms upperExcept87To89_band21_checked
end Nuttall
