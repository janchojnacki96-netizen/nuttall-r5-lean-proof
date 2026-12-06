import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept138To140 : MiddleSchurFineGroupData :=
  ⟨138,140,166,27,#[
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
    #[⟨13225118235,13275926249,-53714,243059,-55014⟩, ⟨13174889134,13225118238,-82994,251818,-84460⟩, ⟨13125228030,13174889137,-51083,157453,-51997⟩, ⟨13076124300,13125228033,-212140,321224,-214476⟩],
    #[⟨13418344150,13466845116,-144224,73903,-145180⟩, ⟨13370363471,13418344153,-106595,140275,-107676⟩, ⟨13322893839,13370363474,-93721,330292,-95578⟩, ⟨13275926246,13322893842,-209903,466616,-212865⟩],
    #[⟨13603242215,13649637268,-266780,27221,-268068⟩, ⟨13557317062,13603242218,-274295,35054,-275650⟩, ⟨13511853926,13557317065,-255192,13417,-256369⟩, ⟨13466845113,13511853929,-310810,171204,-312921⟩],
    #[⟨13780501403,13824966399,-185283,68488,-186395⟩, ⟨13736462704,13780501406,-195761,67343,-196913⟩, ⟨13692843531,13736462707,-197838,80056,-199055⟩, ⟨13649637265,13692843534,-394811,69355,-396844⟩],
    #[⟨13950728483,13993418080,-148898,95794,-149970⟩, ⟨13908427220,13950728486,-167769,27035,-168622⟩, ⟨13866508434,13908427223,-163337,21595,-164147⟩, ⟨13824966396,13866508437,-326706,210212,-329057⟩],
    #[⟨14114460621,14155511554,-19696,154837,-20461⟩, ⟨14073764775,14114460624,-126024,174600,-127341⟩, ⟨14033418923,14073764778,-122023,207897,-123468⟩, ⟨13993418077,14033418926,-354541,161659,-356802⟩],
    #[⟨14272175637,14311709396,-55907,143398,-56780⟩, ⟨14232967698,14272175640,21313,177496,20629⟩, ⟨14194081124,14232967701,-30351,187838,-31307⟩, ⟨14155511551,14194081127,-104130,263757,-105741⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_coarse_checked :
    ((List.range' 2 (27-1)).filter (fun j => !(([21,22,23,24,25,26,27] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 138 140 j (schurCoarseCache 138)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band21_checked : upperExcept138To140.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band22_checked : upperExcept138To140.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band23_checked : upperExcept138To140.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band24_checked : upperExcept138To140.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band25_checked : upperExcept138To140.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band26_checked : upperExcept138To140.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept138To140_band27_checked : upperExcept138To140.fastBand 27 = true := by native_decide

#print axioms upperExcept138To140_coarse_checked
#print axioms upperExcept138To140_band21_checked
#print axioms upperExcept138To140_band22_checked
#print axioms upperExcept138To140_band23_checked
#print axioms upperExcept138To140_band24_checked
#print axioms upperExcept138To140_band25_checked
#print axioms upperExcept138To140_band26_checked
#print axioms upperExcept138To140_band27_checked
end Nuttall
