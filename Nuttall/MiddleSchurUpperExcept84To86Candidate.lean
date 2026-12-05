import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept84To86 : MiddleSchurFineGroupData :=
  ⟨84,86,153,21,#[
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
    #[⟨11554732681,11630987051,-157034,295611,-159016⟩, ⟨11479958716,11554732684,-112013,189960,-113336⟩, ⟨11406617863,11479958719,-129596,207159,-131071⟩, ⟨11334664921,11406617866,-259100,269606,-261415⟩],
    #[⟨11837026053,11908177889,-225016,230354,-227010⟩, ⟨11767134572,11837026056,-108340,209365,-109732⟩, ⟨11698466667,11767134575,-31190,251538,-32428⟩, ⟨11630987048,11698466670,-427775,357441,-431213⟩],
    #[⟨12101865206,12168558657,-236327,-47200,-237156⟩, ⟨12036256474,12101865209,-250899,-4677,-251978⟩, ⟨11971703370,12036256477,-204474,136605,-205968⟩, ⟨11908177886,11971703373,-464721,325978,-468183⟩],
    #[⟨12351288264,12414052175,-168766,-59440,-169245⟩, ⟨12289466810,12351288267,-205509,-18960,-206326⟩, ⟨12228564456,12289466813,-213714,-8751,-214612⟩, ⟨12168558654,12228564459,-433195,116522,-435602⟩],
    #[⟨12586995136,12646269122,-183422,142098,-184848⟩, ⟨12528546879,12586995139,-176511,126229,-177837⟩, ⟨12470905354,12528546882,-216655,57475,-217856⟩, ⟨12414052172,12470905357,-321494,78597,-323246⟩],
    #[⟨12810418623,12866572144,43330,252794,42412⟩, ⟨12754993957,12810418626,-29931,204934,-30960⟩, ⟨12700282511,12754993960,-155133,298813,-157121⟩, ⟨12646269119,12700282514,-384786,286494,-387726⟩],
    #[⟨13022777723,13076124303,-38224,259393,-39528⟩, ⟨12970078776,13022777726,-39264,193209,-40282⟩, ⟨12918014461,12970078779,46074,263295,45122⟩, ⟨12866572141,12918014464,-190862,487263,-193832⟩],
    #[⟨13225118235,13275926249,-99522,101947,-100405⟩, ⟨13174889134,13225118238,-91488,134975,-92480⟩, ⟨13125228030,13174889137,-104740,231318,-106212⟩, ⟨13076124300,13125228033,-216775,299379,-219035⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_coarse_checked :
    ((List.range' 2 (21-1)).filter (fun j => !(([14,15,16,17,18,19,20,21] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 84 86 j (schurCoarseCache 84)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band14_checked : upperExcept84To86.fastBand 14 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band15_checked : upperExcept84To86.fastBand 15 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band16_checked : upperExcept84To86.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band17_checked : upperExcept84To86.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band18_checked : upperExcept84To86.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band19_checked : upperExcept84To86.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band20_checked : upperExcept84To86.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept84To86_band21_checked : upperExcept84To86.fastBand 21 = true := by native_decide

#print axioms upperExcept84To86_coarse_checked
#print axioms upperExcept84To86_band14_checked
#print axioms upperExcept84To86_band15_checked
#print axioms upperExcept84To86_band16_checked
#print axioms upperExcept84To86_band17_checked
#print axioms upperExcept84To86_band18_checked
#print axioms upperExcept84To86_band19_checked
#print axioms upperExcept84To86_band20_checked
#print axioms upperExcept84To86_band21_checked
end Nuttall
