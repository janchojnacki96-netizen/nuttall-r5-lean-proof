import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept90To92 : MiddleSchurFineGroupData :=
  ⟨90,92,155,22,#[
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
    #[⟨11837026053,11908177889,-163760,227230,-165472⟩, ⟨11767134572,11837026056,-136325,175629,-137691⟩, ⟨11698466667,11767134575,-169667,223084,-171387⟩, ⟨11630987048,11698466670,-386170,299332,-389172⟩],
    #[⟨12101865206,12168558657,-160479,167302,-161915⟩, ⟨12036256474,12101865209,-159355,104440,-160510⟩, ⟨11971703370,12036256477,-38764,147936,-39582⟩, ⟨11908177886,11971703373,-382252,460180,-385941⟩],
    #[⟨12351288264,12414052175,-88121,250577,-89604⟩, ⟨12289466810,12351288267,-87743,292781,-89410⟩, ⟨12228564456,12289466813,-138786,154894,-140072⟩, ⟨12168558654,12228564459,-217701,185335,-219466⟩],
    #[⟨12586995136,12646269122,-78438,246874,-79863⟩, ⟨12528546879,12586995139,-128148,252649,-129816⟩, ⟨12470905354,12528546882,-7442,209672,-8393⟩, ⟨12414052172,12470905357,-203963,457817,-206861⟩],
    #[⟨12810418623,12866572144,-139040,-26148,-139535⟩, ⟨12754993957,12810418626,-168843,79354,-169930⟩, ⟨12700282511,12754993960,-184220,137444,-185629⟩, ⟨12646269119,12700282514,-299297,244488,-301678⟩],
    #[⟨13022777723,13076124303,-228836,-69276,-229535⟩, ⟨12970078776,13022777726,-153504,-10922,-154129⟩, ⟨12918014461,12970078779,-224361,7106,-225375⟩, ⟨12866572141,12918014464,-330447,110575,-332378⟩],
    #[⟨13225118235,13275926249,-227234,-43582,-228039⟩, ⟨13174889134,13225118238,-203726,-97570,-204191⟩, ⟨13125228030,13174889137,-234371,-33626,-235250⟩, ⟨13076124300,13125228033,-456535,143349,-459162⟩],
    #[⟨13418344150,13466845116,-175216,191495,-176822⟩, ⟨13370363471,13418344153,-207988,69437,-209203⟩, ⟨13322893839,13370363474,-237550,89833,-238984⟩, ⟨13275926246,13322893842,-445100,101892,-447495⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_coarse_checked :
    ((List.range' 2 (22-1)).filter (fun j => !(([15,16,17,18,19,20,21,22] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 90 92 j (schurCoarseCache 90)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band15_checked : upperExcept90To92.fastBand 15 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band16_checked : upperExcept90To92.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band17_checked : upperExcept90To92.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band18_checked : upperExcept90To92.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band19_checked : upperExcept90To92.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band20_checked : upperExcept90To92.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band21_checked : upperExcept90To92.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept90To92_band22_checked : upperExcept90To92.fastBand 22 = true := by native_decide

#print axioms upperExcept90To92_coarse_checked
#print axioms upperExcept90To92_band15_checked
#print axioms upperExcept90To92_band16_checked
#print axioms upperExcept90To92_band17_checked
#print axioms upperExcept90To92_band18_checked
#print axioms upperExcept90To92_band19_checked
#print axioms upperExcept90To92_band20_checked
#print axioms upperExcept90To92_band21_checked
#print axioms upperExcept90To92_band22_checked
end Nuttall
