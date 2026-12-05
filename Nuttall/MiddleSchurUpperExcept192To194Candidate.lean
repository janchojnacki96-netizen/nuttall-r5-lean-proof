import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept192To194 : MiddleSchurFineGroupData :=
  ⟨192,194,175,33,#[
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
    #[⟨14424300449,14462425467,-182845,64700,-183929⟩, ⟨14386475361,14424300452,-204582,78784,-205823⟩, ⟨14348946290,14386475364,-188779,67791,-189903⟩, ⟨14311709393,14348946293,-288922,239896,-291238⟩],
    #[⟨14571218060,14608031523,-222167,168571,-223878⟩, ⟨14534681524,14571218063,-162511,159762,-163923⟩, ⟨14498418457,14534681527,-192119,97861,-193389⟩, ⟨14462425464,14498418460,-345092,170426,-347350⟩],
    #[⟨14713273389,14748862740,-193745,154931,-195272⟩, ⟨14677940437,14713273392,-225854,97882,-227272⟩, ⟨14642860819,14677940440,-89380,92539,-90177⟩, ⟨14608031520,14642860822,-276803,270569,-279200⟩],
    #[⟨14850778157,14885222361,-131905,51545,-132709⟩, ⟨14816571964,14850778160,-132321,105051,-133361⟩, ⟨14782601053,14816571967,-161936,32403,-162787⟩, ⟨14748862737,14782601056,-234030,84135,-235424⟩],
    #[⟨14984015022,15017385628,-25110,151380,-25883⟩, ⟨14950865896,14984015025,-98197,123315,-99167⟩, ⟨14917935808,14950865899,-105422,155030,-106563⟩, ⟨14885222358,14917935811,-229590,228396,-231596⟩],
    #[⟨15113241084,15145603129,-91185,111131,-92071⟩, ⟨15081085607,15113241087,-43313,162353,-44214⟩, ⟨15049134506,15081085610,-52964,228665,-54198⟩, ⟨15017385625,15049134509,-177018,259557,-178930⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_coarse_checked :
    ((List.range' 2 (33-1)).filter (fun j => !(([28,29,30,31,32,33] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 192 194 j (schurCoarseCache 192)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band28_checked : upperExcept192To194.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band29_checked : upperExcept192To194.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band30_checked : upperExcept192To194.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band31_checked : upperExcept192To194.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band32_checked : upperExcept192To194.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept192To194_band33_checked : upperExcept192To194.fastBand 33 = true := by native_decide

#print axioms upperExcept192To194_coarse_checked
#print axioms upperExcept192To194_band28_checked
#print axioms upperExcept192To194_band29_checked
#print axioms upperExcept192To194_band30_checked
#print axioms upperExcept192To194_band31_checked
#print axioms upperExcept192To194_band32_checked
#print axioms upperExcept192To194_band33_checked
end Nuttall
