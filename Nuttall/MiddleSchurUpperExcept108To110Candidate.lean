import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept108To110 : MiddleSchurFineGroupData :=
  ⟨108,110,160,24,#[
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
    #[⟨12351288264,12414052175,-201815,82946,-203062⟩, ⟨12289466810,12351288267,-290175,103255,-291898⟩, ⟨12228564456,12289466813,-270673,113349,-272355⟩, ⟨12168558654,12228564459,-509834,113491,-512564⟩],
    #[⟨12586995136,12646269122,61613,225767,60894⟩, ⟨12528546879,12586995139,-112463,286310,-114209⟩, ⟨12470905354,12528546882,-229459,382049,-232137⟩, ⟨12414052172,12470905357,-248474,292670,-250844⟩],
    #[⟨12810418623,12866572144,-54289,139964,-55140⟩, ⟨12754993957,12810418626,-69015,236682,-70354⟩, ⟨12700282511,12754993960,-132392,283400,-134213⟩, ⟨12646269119,12700282514,-133408,360666,-135572⟩],
    #[⟨13022777723,13076124303,-87900,196077,-89144⟩, ⟨12970078776,13022777726,-100908,159296,-102048⟩, ⟨12918014461,12970078779,-29991,164814,-30844⟩, ⟨12866572141,12918014464,-198259,305866,-200467⟩],
    #[⟨13225118235,13275926249,-118847,16963,-119442⟩, ⟨13174889134,13225118238,-129441,39797,-130182⟩, ⟨13125228030,13174889137,-147267,118401,-148431⟩, ⟨13076124300,13125228033,-316718,287990,-319366⟩],
    #[⟨13418344150,13466845116,-154828,8602,-155544⟩, ⟨13370363471,13418344153,-134807,48852,-135612⟩, ⟨13322893839,13370363474,-138468,36304,-139234⟩, ⟨13275926246,13322893842,-260694,138380,-262442⟩],
    #[⟨13603242215,13649637268,-189822,-28367,-190529⟩, ⟨13557317062,13603242218,-212598,-5053,-213507⟩, ⟨13511853926,13557317065,-189160,21701,-190084⟩, ⟨13466845113,13511853929,-373471,169524,-375849⟩],
    #[⟨13780501403,13824966399,-112402,140159,-113508⟩, ⟨13736462704,13780501406,-227760,90968,-229156⟩, ⟨13692843531,13736462707,-179843,135496,-181224⟩, ⟨13649637265,13692843534,-352952,78957,-354844⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_coarse_checked :
    ((List.range' 2 (24-1)).filter (fun j => !(([17,18,19,20,21,22,23,24] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 108 110 j (schurCoarseCache 108)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band17_checked : upperExcept108To110.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band18_checked : upperExcept108To110.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band19_checked : upperExcept108To110.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band20_checked : upperExcept108To110.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band21_checked : upperExcept108To110.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band22_checked : upperExcept108To110.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band23_checked : upperExcept108To110.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept108To110_band24_checked : upperExcept108To110.fastBand 24 = true := by native_decide

#print axioms upperExcept108To110_coarse_checked
#print axioms upperExcept108To110_band17_checked
#print axioms upperExcept108To110_band18_checked
#print axioms upperExcept108To110_band19_checked
#print axioms upperExcept108To110_band20_checked
#print axioms upperExcept108To110_band21_checked
#print axioms upperExcept108To110_band22_checked
#print axioms upperExcept108To110_band23_checked
#print axioms upperExcept108To110_band24_checked
end Nuttall
