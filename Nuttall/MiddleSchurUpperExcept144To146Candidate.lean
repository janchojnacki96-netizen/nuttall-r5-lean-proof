import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept144To146 : MiddleSchurFineGroupData :=
  ⟨144,146,167,28,#[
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
    #[⟨13418344150,13466845116,-113487,212945,-114917⟩, ⟨13370363471,13418344153,-141488,252772,-143215⟩, ⟨13322893839,13370363474,-84471,222254,-85814⟩, ⟨13275926246,13322893842,-360362,268032,-363114⟩],
    #[⟨13603242215,13649637268,-48262,210714,-49396⟩, ⟨13557317062,13603242218,-104913,176167,-106144⟩, ⟨13511853926,13557317065,-153033,255725,-154823⟩, ⟨13466845113,13511853929,-332130,367108,-335192⟩],
    #[⟨13780501403,13824966399,12005,155616,11376⟩, ⟨13736462704,13780501406,-44647,227937,-45841⟩, ⟨13692843531,13736462707,-44669,201501,-45747⟩, ⟨13649637265,13692843534,-154910,300380,-156904⟩],
    #[⟨13950728483,13993418080,-145825,180339,-147254⟩, ⟨13908427220,13950728486,-145976,147044,-147259⟩, ⟨13866508434,13908427223,1388,138938,785⟩, ⟨13824966396,13866508437,-176070,323605,-178258⟩],
    #[⟨14114460621,14155511554,-163795,-51097,-164289⟩, ⟨14073764775,14114460624,-217008,60977,-218226⟩, ⟨14033418923,14073764778,-265698,100585,-267302⟩, ⟨13993418077,14033418926,-348477,202346,-350889⟩],
    #[⟨14272175637,14311709396,-91612,-24464,-91906⟩, ⟨14232967698,14272175640,-161802,16578,-162583⟩, ⟨14194081124,14232967701,-227743,75276,-229070⟩, ⟨14155511551,14194081127,-365593,109923,-367675⟩],
    #[⟨14424300449,14462425467,-202899,36589,-203948⟩, ⟨14386475361,14424300452,-149052,-20797,-149614⟩, ⟨14348946290,14386475364,-167944,62340,-168953⟩, ⟨14311709393,14348946293,-279673,155298,-281578⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_coarse_checked :
    ((List.range' 2 (28-1)).filter (fun j => !(([22,23,24,25,26,27,28] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 144 146 j (schurCoarseCache 144)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band22_checked : upperExcept144To146.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band23_checked : upperExcept144To146.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band24_checked : upperExcept144To146.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band25_checked : upperExcept144To146.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band26_checked : upperExcept144To146.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band27_checked : upperExcept144To146.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept144To146_band28_checked : upperExcept144To146.fastBand 28 = true := by native_decide

#print axioms upperExcept144To146_coarse_checked
#print axioms upperExcept144To146_band22_checked
#print axioms upperExcept144To146_band23_checked
#print axioms upperExcept144To146_band24_checked
#print axioms upperExcept144To146_band25_checked
#print axioms upperExcept144To146_band26_checked
#print axioms upperExcept144To146_band27_checked
#print axioms upperExcept144To146_band28_checked
end Nuttall
