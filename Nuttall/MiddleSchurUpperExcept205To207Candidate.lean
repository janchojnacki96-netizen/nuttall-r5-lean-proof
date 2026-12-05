import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept205To207 : MiddleSchurFineGroupData :=
  ⟨205,207,177,34,#[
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
    #[],
    #[],
    #[⟨14713273389,14748862740,-125451,249804,-127094⟩, ⟨14677940437,14713273392,-115504,172611,-116766⟩, ⟨14642860819,14677940440,-117393,107659,-118379⟩, ⟨14608031520,14642860822,-290018,334704,-292754⟩],
    #[⟨14850778157,14885222361,5398,145611,4784⟩, ⟨14816571964,14850778160,52261,229293,51485⟩, ⟨14782601053,14816571967,-29884,266952,-31184⟩, ⟨14748862737,14782601056,-150035,434942,-152597⟩],
    #[⟨14984015022,15017385628,-113508,207863,-114916⟩, ⟨14950865896,14984015025,-104161,148946,-105270⟩, ⟨14917935808,14950865899,-11585,154403,-12312⟩, ⟨14885222358,14917935811,-67550,252801,-68953⟩],
    #[⟨15113241084,15145603129,-91403,125655,-92354⟩, ⟨15081085607,15113241087,-48121,167792,-49067⟩, ⟨15049134506,15081085610,-27405,67777,-27822⟩, ⟨15017385625,15049134509,-203443,296037,-205630⟩],
    #[⟨15238690879,15270103651,-172869,118772,-174146⟩, ⟨15207471178,15238690882,-226659,125454,-228201⟩, ⟨15176442574,15207471181,-122324,147384,-123505⟩, ⟨15145603126,15176442577,-118835,197564,-120221⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_coarse_checked :
    ((List.range' 2 (34-1)).filter (fun j => !(([30,31,32,33,34] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 205 207 j (schurCoarseCache 205)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_band30_checked : upperExcept205To207.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_band31_checked : upperExcept205To207.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_band32_checked : upperExcept205To207.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_band33_checked : upperExcept205To207.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept205To207_band34_checked : upperExcept205To207.fastBand 34 = true := by native_decide

#print axioms upperExcept205To207_coarse_checked
#print axioms upperExcept205To207_band30_checked
#print axioms upperExcept205To207_band31_checked
#print axioms upperExcept205To207_band32_checked
#print axioms upperExcept205To207_band33_checked
#print axioms upperExcept205To207_band34_checked
end Nuttall
