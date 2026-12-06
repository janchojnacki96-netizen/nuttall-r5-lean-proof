import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept186To188 : MiddleSchurFineGroupData :=
  ⟨186,188,174,32,#[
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
    #[],
    #[⟨14424300449,14462425467,-240588,207397,-242550⟩, ⟨14386475361,14424300452,-203559,141568,-205071⟩, ⟨14348946290,14386475364,-242330,156664,-244077⟩, ⟨14311709393,14348946293,-230853,176756,-232638⟩],
    #[⟨14571218060,14608031523,-51769,159297,-52694⟩, ⟨14534681524,14571218063,-52498,175133,-53495⟩, ⟨14498418457,14534681527,-45814,120197,-46541⟩, ⟨14462425464,14498418460,-389173,250125,-391973⟩],
    #[⟨14713273389,14748862740,-46388,100315,-47031⟩, ⟨14677940437,14713273392,-49432,159648,-50348⟩, ⟨14642860819,14677940440,-48328,159929,-49240⟩, ⟨14608031520,14642860822,-116659,200270,-118047⟩],
    #[⟨14850778157,14885222361,-79700,148128,-80698⟩, ⟨14816571964,14850778160,-82793,137892,-83760⟩, ⟨14782601053,14816571967,-123141,157288,-124369⟩, ⟨14748862737,14782601056,-234717,247260,-236828⟩],
    #[⟨14984015022,15017385628,-112081,168587,-113310⟩, ⟨14950865896,14984015025,-30881,183597,-31821⟩, ⟨14917935808,14950865899,-90050,226931,-91438⟩, ⟨14885222358,14917935811,-196828,239463,-198739⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_coarse_checked :
    ((List.range' 2 (32-1)).filter (fun j => !(([28,29,30,31,32] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 186 188 j (schurCoarseCache 186)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_band28_checked : upperExcept186To188.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_band29_checked : upperExcept186To188.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_band30_checked : upperExcept186To188.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_band31_checked : upperExcept186To188.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept186To188_band32_checked : upperExcept186To188.fastBand 32 = true := by native_decide

#print axioms upperExcept186To188_coarse_checked
#print axioms upperExcept186To188_band28_checked
#print axioms upperExcept186To188_band29_checked
#print axioms upperExcept186To188_band30_checked
#print axioms upperExcept186To188_band31_checked
#print axioms upperExcept186To188_band32_checked
end Nuttall
