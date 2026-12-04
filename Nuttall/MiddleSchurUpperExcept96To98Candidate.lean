import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept96To98 : MiddleSchurFineGroupData :=
  ⟨96,98,157,23,#[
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
    #[⟨12101865206,12168558657,-242852,66055,-244205⟩, ⟨12036256474,12101865209,-288001,65650,-289550⟩, ⟨11971703370,12036256477,-326825,189314,-329085⟩, ⟨11908177886,11971703373,-396725,298185,-399768⟩],
    #[⟨12351288264,12414052175,-177029,135520,-178398⟩, ⟨12289466810,12351288267,-111861,20011,-112439⟩, ⟨12228564456,12289466813,-114921,33033,-115569⟩, ⟨12168558654,12228564459,-356877,266650,-359607⟩],
    #[⟨12586995136,12646269122,-79714,208341,-80976⟩, ⟨12528546879,12586995139,-81655,198223,-82881⟩, ⟨12470905354,12528546882,-124720,124557,-125812⟩, ⟨12414052172,12470905357,-383146,215623,-385768⟩],
    #[⟨12810418623,12866572144,-116178,66443,-116978⟩, ⟨12754993957,12810418626,-170074,164274,-171538⟩, ⟨12700282511,12754993960,-158790,122399,-160022⟩, ⟨12646269119,12700282514,-261968,312960,-264486⟩],
    #[⟨13022777723,13076124303,-21075,220640,-22134⟩, ⟨12970078776,13022777726,-172106,182439,-173659⟩, ⟨12918014461,12970078779,-129807,232839,-131395⟩, ⟨12866572141,12918014464,-277797,180076,-279802⟩],
    #[⟨13225118235,13275926249,-10266,214694,-11251⟩, ⟨13174889134,13225118238,53908,205433,53244⟩, ⟨13125228030,13174889137,42458,232246,41627⟩, ⟨13076124300,13125228033,-211119,331255,-213494⟩],
    #[⟨13418344150,13466845116,-101927,114994,-102877⟩, ⟨13370363471,13418344153,-34430,212304,-35511⟩, ⟨13322893839,13370363474,-118440,212428,-119889⟩, ⟨13275926246,13322893842,-205367,323338,-207682⟩],
    #[⟨13603242215,13649637268,-132674,23230,-133357⟩, ⟨13557317062,13603242218,-82367,27807,-82850⟩, ⟨13511853926,13557317065,-120178,91431,-121105⟩, ⟨13466845113,13511853929,-317839,241141,-320287⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_coarse_checked :
    ((List.range' 2 (23-1)).filter (fun j => !(([16,17,18,19,20,21,22,23] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 96 98 j (schurCoarseCache 96)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band16_checked : upperExcept96To98.fastBand 16 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band17_checked : upperExcept96To98.fastBand 17 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band18_checked : upperExcept96To98.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band19_checked : upperExcept96To98.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band20_checked : upperExcept96To98.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band21_checked : upperExcept96To98.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band22_checked : upperExcept96To98.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept96To98_band23_checked : upperExcept96To98.fastBand 23 = true := by native_decide

#print axioms upperExcept96To98_coarse_checked
#print axioms upperExcept96To98_band16_checked
#print axioms upperExcept96To98_band17_checked
#print axioms upperExcept96To98_band18_checked
#print axioms upperExcept96To98_band19_checked
#print axioms upperExcept96To98_band20_checked
#print axioms upperExcept96To98_band21_checked
#print axioms upperExcept96To98_band22_checked
#print axioms upperExcept96To98_band23_checked
end Nuttall
