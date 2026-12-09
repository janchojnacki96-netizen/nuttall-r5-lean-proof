import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept93To95 : MiddleSchurFineGroupData :=
  ⟨93,95,156,22,#[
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
    #[⟨12101865206,12168558657,-126134,133146,-127270⟩, ⟨12036256474,12101865209,-98005,113702,-98932⟩, ⟨11971703370,12036256477,-130495,148331,-131716⟩, ⟨11908177886,11971703373,-321579,259021,-324122⟩],
    #[⟨12351288264,12414052175,-89256,208571,-90560⟩, ⟨12289466810,12351288267,-111861,211862,-113279⟩, ⟨12228564456,12289466813,-74644,184809,-75780⟩, ⟨12168558654,12228564459,-296385,387463,-299380⟩],
    #[⟨12586995136,12646269122,-70089,196333,-71256⟩, ⟨12528546879,12586995139,-153177,154026,-154523⟩, ⟨12470905354,12528546882,-147512,137893,-148762⟩, ⟨12414052172,12470905357,-211814,308928,-214094⟩],
    #[⟨12810418623,12866572144,-6656,215998,-7631⟩, ⟨12754993957,12810418626,55246,221954,54516⟩, ⟨12700282511,12754993960,-106757,232284,-108242⟩, ⟨12646269119,12700282514,-215200,436893,-218056⟩],
    #[⟨13022777723,13076124303,-79074,143614,-80049⟩, ⟨12970078776,13022777726,-135685,213592,-137215⟩, ⟨12918014461,12970078779,-137048,211665,-138575⟩, ⟨12866572141,12918014464,-104966,387054,-107121⟩],
    #[⟨13225118235,13275926249,-121012,1342,-121548⟩, ⟨13174889134,13225118238,-117427,-8399,-117905⟩, ⟨13125228030,13174889137,-155288,106053,-156433⟩, ⟨13076124300,13125228033,-233760,269485,-235964⟩],
    #[⟨13418344150,13466845116,-231256,-17571,-232192⟩, ⟨13370363471,13418344153,-187948,-61777,-188501⟩, ⟨13322893839,13370363474,-217878,30201,-218965⟩, ⟨13275926246,13322893842,-333196,194227,-335506⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_coarse_checked :
    ((List.range' 2 (22-1)).filter (fun j => !(([16,17,18,19,20,21,22] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 93 95 j (schurCoarseCache 93)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band16_checked : upperExcept93To95.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band17_checked : upperExcept93To95.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band18_checked : upperExcept93To95.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band19_checked : upperExcept93To95.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band20_checked : upperExcept93To95.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band21_checked : upperExcept93To95.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept93To95_band22_checked : upperExcept93To95.fastBand 22 = true := by native_decide

#print axioms upperExcept93To95_coarse_checked
#print axioms upperExcept93To95_band16_checked
#print axioms upperExcept93To95_band17_checked
#print axioms upperExcept93To95_band18_checked
#print axioms upperExcept93To95_band19_checked
#print axioms upperExcept93To95_band20_checked
#print axioms upperExcept93To95_band21_checked
#print axioms upperExcept93To95_band22_checked
end Nuttall
