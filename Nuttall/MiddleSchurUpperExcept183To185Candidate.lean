import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept183To185 : MiddleSchurFineGroupData :=
  ⟨183,185,174,32,#[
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
    #[⟨14272175637,14311709396,-182098,287609,-184155⟩, ⟨14232967698,14272175640,-147245,134427,-148479⟩, ⟨14194081124,14232967701,-130034,52456,-130833⟩, ⟨14155511551,14194081127,-231683,175643,-233467⟩],
    #[⟨14424300449,14462425467,-18222,120327,-18829⟩, ⟨14386475361,14424300452,-55991,199855,-57112⟩, ⟨14348946290,14386475364,-55945,244923,-57263⟩, ⟨14311709393,14348946293,-263944,422537,-266950⟩],
    #[⟨14571218060,14608031523,-70502,133805,-71397⟩, ⟨14534681524,14571218063,-115320,156613,-116511⟩, ⟨14498418457,14534681527,-9111,103818,-9606⟩, ⟨14462425464,14498418460,-131855,246155,-133511⟩],
    #[⟨14713273389,14748862740,-29012,184522,-29947⟩, ⟨14677940437,14713273392,-50547,203263,-51659⟩, ⟨14642860819,14677940440,-106114,141584,-107199⟩, ⟨14608031520,14642860822,-261107,280483,-263479⟩],
    #[⟨14850778157,14885222361,-166001,136575,-167326⟩, ⟨14816571964,14850778160,-175112,154003,-176553⟩, ⟨14782601053,14816571967,-140780,232865,-142416⟩, ⟨14748862737,14782601056,-101729,256363,-103297⟩],
    #[⟨14984015022,15017385628,-204998,-16837,-205822⟩, ⟨14950865896,14984015025,-132731,-23796,-133208⟩, ⟨14917935808,14950865899,-130284,-19010,-130772⟩, ⟨14885222358,14917935811,-329975,246751,-332501⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_coarse_checked :
    ((List.range' 2 (32-1)).filter (fun j => !(([27,28,29,30,31,32] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 183 185 j (schurCoarseCache 183)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band27_checked : upperExcept183To185.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band28_checked : upperExcept183To185.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band29_checked : upperExcept183To185.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band30_checked : upperExcept183To185.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band31_checked : upperExcept183To185.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept183To185_band32_checked : upperExcept183To185.fastBand 32 = true := by native_decide

#print axioms upperExcept183To185_coarse_checked
#print axioms upperExcept183To185_band27_checked
#print axioms upperExcept183To185_band28_checked
#print axioms upperExcept183To185_band29_checked
#print axioms upperExcept183To185_band30_checked
#print axioms upperExcept183To185_band31_checked
#print axioms upperExcept183To185_band32_checked
end Nuttall
