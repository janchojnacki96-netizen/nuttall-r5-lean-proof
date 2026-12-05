import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept141To143 : MiddleSchurFineGroupData :=
  ⟨141,143,167,28,#[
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
    #[⟨13418344150,13466845116,-132226,258414,-133937⟩, ⟨13370363471,13418344153,-131623,276013,-133408⟩, ⟨13322893839,13370363474,-163157,245813,-164948⟩, ⟨13275926246,13322893842,-131584,300184,-133475⟩],
    #[⟨13603242215,13649637268,-60898,151995,-61831⟩, ⟨13557317062,13603242218,-56163,155473,-57090⟩, ⟨13511853926,13557317065,1463,172742,713⟩, ⟨13466845113,13511853929,-102176,328232,-104061⟩],
    #[⟨13780501403,13824966399,-235977,42840,-237198⟩, ⟨13736462704,13780501406,-133621,162537,-134918⟩, ⟨13692843531,13736462707,-206708,156726,-208300⟩, ⟨13649637265,13692843534,-203088,286204,-205231⟩],
    #[⟨13950728483,13993418080,-173167,27588,-174046⟩, ⟨13908427220,13950728486,-199650,12306,-200579⟩, ⟨13866508434,13908427223,-258455,27286,-259707⟩, ⟨13824966396,13866508437,-361548,247312,-364214⟩],
    #[⟨14114460621,14155511554,-155942,-365,-156624⟩, ⟨14073764775,14114460624,-149792,-10907,-150401⟩, ⟨14033418923,14073764778,-167040,55825,-168016⟩, ⟨13993418077,14033418926,-271143,222308,-273304⟩],
    #[⟨14272175637,14311709396,-184976,151755,-186451⟩, ⟨14232967698,14272175640,-132673,99626,-133691⟩, ⟨14194081124,14232967701,-179860,-1217,-180643⟩, ⟨14155511551,14194081127,-328064,201433,-330383⟩],
    #[⟨14424300449,14462425467,24177,136616,23684⟩, ⟨14386475361,14424300452,-59630,149711,-60547⟩, ⟨14348946290,14386475364,-81391,183018,-82549⟩, ⟨14311709393,14348946293,-244067,242603,-246198⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_coarse_checked :
    ((List.range' 2 (28-1)).filter (fun j => !(([22,23,24,25,26,27,28] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 141 143 j (schurCoarseCache 141)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band22_checked : upperExcept141To143.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band23_checked : upperExcept141To143.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band24_checked : upperExcept141To143.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band25_checked : upperExcept141To143.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band26_checked : upperExcept141To143.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band27_checked : upperExcept141To143.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept141To143_band28_checked : upperExcept141To143.fastBand 28 = true := by native_decide

#print axioms upperExcept141To143_coarse_checked
#print axioms upperExcept141To143_band22_checked
#print axioms upperExcept141To143_band23_checked
#print axioms upperExcept141To143_band24_checked
#print axioms upperExcept141To143_band25_checked
#print axioms upperExcept141To143_band26_checked
#print axioms upperExcept141To143_band27_checked
#print axioms upperExcept141To143_band28_checked
end Nuttall
