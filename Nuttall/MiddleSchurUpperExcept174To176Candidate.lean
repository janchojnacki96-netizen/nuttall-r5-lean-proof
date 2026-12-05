import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept174To176 : MiddleSchurFineGroupData :=
  ⟨174,176,172,31,#[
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
    #[⟨14114460621,14155511554,-133322,201464,-134788⟩, ⟨14073764775,14114460624,-128419,154132,-129657⟩, ⟨14033418923,14073764778,-109992,219260,-111434⟩, ⟨13993418077,14033418926,-199175,212307,-200977⟩],
    #[⟨14272175637,14311709396,-202354,-12607,-203185⟩, ⟨14232967698,14272175640,-260279,161174,-262125⟩, ⟨14194081124,14232967701,-254838,114331,-256455⟩, ⟨14155511551,14194081127,-212794,159964,-214427⟩],
    #[⟨14424300449,14462425467,-178117,-8363,-178861⟩, ⟨14386475361,14424300452,-309982,32883,-311484⟩, ⟨14348946290,14386475364,-276889,46051,-278303⟩, ⟨14311709393,14348946293,-386420,34870,-388265⟩],
    #[⟨14571218060,14608031523,-164364,144872,-165718⟩, ⟨14534681524,14571218063,-151967,143948,-153263⟩, ⟨14498418457,14534681527,-168347,13366,-169143⟩, ⟨14462425464,14498418460,-271151,111913,-272829⟩],
    #[⟨14713273389,14748862740,46762,165598,46241⟩, ⟨14677940437,14713273392,-24785,205449,-25794⟩, ⟨14642860819,14677940440,-62997,201423,-64155⟩, ⟨14608031520,14642860822,-355804,254047,-358475⟩],
    #[⟨14850778157,14885222361,21468,184191,20755⟩, ⟨14816571964,14850778160,18724,187436,17985⟩, ⟨14782601053,14816571967,60567,135779,60237⟩, ⟨14748862737,14782601056,-51814,247310,-53124⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_coarse_checked :
    ((List.range' 2 (31-1)).filter (fun j => !(([26,27,28,29,30,31] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 174 176 j (schurCoarseCache 174)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band26_checked : upperExcept174To176.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band27_checked : upperExcept174To176.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band28_checked : upperExcept174To176.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band29_checked : upperExcept174To176.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band30_checked : upperExcept174To176.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept174To176_band31_checked : upperExcept174To176.fastBand 31 = true := by native_decide

#print axioms upperExcept174To176_coarse_checked
#print axioms upperExcept174To176_band26_checked
#print axioms upperExcept174To176_band27_checked
#print axioms upperExcept174To176_band28_checked
#print axioms upperExcept174To176_band29_checked
#print axioms upperExcept174To176_band30_checked
#print axioms upperExcept174To176_band31_checked
end Nuttall
