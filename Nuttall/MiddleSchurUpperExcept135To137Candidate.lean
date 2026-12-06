import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept135To137 : MiddleSchurFineGroupData :=
  ⟨135,137,165,27,#[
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
    #[⟨13225118235,13275926249,-194264,64611,-195398⟩, ⟨13174889134,13225118238,-201008,177376,-202665⟩, ⟨13125228030,13174889137,-276770,251679,-279084⟩, ⟨13076124300,13125228033,-276804,290111,-279287⟩],
    #[⟨13418344150,13466845116,-199672,69072,-200849⟩, ⟨13370363471,13418344153,-240435,-11189,-241439⟩, ⟨13322893839,13370363474,-240433,31292,-241623⟩, ⟨13275926246,13322893842,-296130,156556,-298112⟩],
    #[⟨13603242215,13649637268,-89352,37609,-89908⟩, ⟨13557317062,13603242218,-95138,52907,-95787⟩, ⟨13511853926,13557317065,-212560,125291,-214040⟩, ⟨13466845113,13511853929,-397271,287715,-400271⟩],
    #[⟨13780501403,13824966399,-78483,176249,-79599⟩, ⟨13736462704,13780501406,-156801,125879,-158039⟩, ⟨13692843531,13736462707,-196137,135507,-197590⟩, ⟨13649637265,13692843534,-261576,216898,-263671⟩],
    #[⟨13950728483,13993418080,-81559,148553,-82567⟩, ⟨13908427220,13950728486,28004,155710,27444⟩, ⟨13866508434,13908427223,-90028,246330,-91501⟩, ⟨13824966396,13866508437,-169706,385965,-172139⟩],
    #[⟨14114460621,14155511554,-63318,104332,-64053⟩, ⟨14073764775,14114460624,-38214,79669,-38731⟩, ⟨14033418923,14073764778,-38002,156786,-38855⟩, ⟨13993418077,14033418926,-162734,316490,-164833⟩],
    #[⟨14272175637,14311709396,-99706,107414,-100613⟩, ⟨14232967698,14272175640,-86978,84327,-87729⟩, ⟨14194081124,14232967701,-24016,74803,-24449⟩, ⟨14155511551,14194081127,-148087,222172,-149709⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_coarse_checked :
    ((List.range' 2 (27-1)).filter (fun j => !(([21,22,23,24,25,26,27] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 135 137 j (schurCoarseCache 135)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band21_checked : upperExcept135To137.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band22_checked : upperExcept135To137.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band23_checked : upperExcept135To137.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band24_checked : upperExcept135To137.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band25_checked : upperExcept135To137.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band26_checked : upperExcept135To137.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept135To137_band27_checked : upperExcept135To137.fastBand 27 = true := by native_decide

#print axioms upperExcept135To137_coarse_checked
#print axioms upperExcept135To137_band21_checked
#print axioms upperExcept135To137_band22_checked
#print axioms upperExcept135To137_band23_checked
#print axioms upperExcept135To137_band24_checked
#print axioms upperExcept135To137_band25_checked
#print axioms upperExcept135To137_band26_checked
#print axioms upperExcept135To137_band27_checked
end Nuttall
