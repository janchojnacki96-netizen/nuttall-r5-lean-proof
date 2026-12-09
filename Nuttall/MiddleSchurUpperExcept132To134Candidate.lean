import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept132To134 : MiddleSchurFineGroupData :=
  ⟨132,134,165,27,#[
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
    #[⟨13225118235,13275926249,-264082,105945,-265703⟩, ⟨13174889134,13225118238,-259095,95224,-260647⟩, ⟨13125228030,13174889137,-221871,50327,-223063⟩, ⟨13076124300,13125228033,-425486,148478,-427999⟩],
    #[⟨13418344150,13466845116,-131174,114250,-132249⟩, ⟨13370363471,13418344153,-123499,84784,-124411⟩, ⟨13322893839,13370363474,-72132,65838,-72737⟩, ⟨13275926246,13322893842,-381365,263825,-384190⟩],
    #[⟨13603242215,13649637268,-66605,208196,-67809⟩, ⟨13557317062,13603242218,-63968,227877,-65246⟩, ⟨13511853926,13557317065,-155947,171868,-157383⟩, ⟨13466845113,13511853929,-239905,197268,-241820⟩],
    #[⟨13780501403,13824966399,-84599,151819,-85635⟩, ⟨13736462704,13780501406,-95143,179080,-96344⟩, ⟨13692843531,13736462707,-29922,231813,-31068⟩, ⟨13649637265,13692843534,-186347,422236,-189012⟩],
    #[⟨13950728483,13993418080,-67369,93085,-68072⟩, ⟨13908427220,13950728486,-56019,84747,-56636⟩, ⟨13866508434,13908427223,-61944,83512,-62581⟩, ⟨13824966396,13866508437,-145226,149414,-146517⟩],
    #[⟨14114460621,14155511554,-81501,102147,-82306⟩, ⟨14073764775,14114460624,-80793,89786,-81540⟩, ⟨14033418923,14073764778,-65255,75804,-65873⟩, ⟨13993418077,14033418926,-184631,179621,-186226⟩],
    #[⟨14272175637,14311709396,-15206,198638,-16143⟩, ⟨14232967698,14272175640,-55242,142525,-56108⟩, ⟨14194081124,14232967701,-68891,179826,-69980⟩, ⟨14155511551,14194081127,-230922,234218,-232959⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_coarse_checked :
    ((List.range' 2 (27-1)).filter (fun j => !(([21,22,23,24,25,26,27] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 132 134 j (schurCoarseCache 132)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band21_checked : upperExcept132To134.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band22_checked : upperExcept132To134.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band23_checked : upperExcept132To134.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band24_checked : upperExcept132To134.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band25_checked : upperExcept132To134.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band26_checked : upperExcept132To134.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept132To134_band27_checked : upperExcept132To134.fastBand 27 = true := by native_decide

#print axioms upperExcept132To134_coarse_checked
#print axioms upperExcept132To134_band21_checked
#print axioms upperExcept132To134_band22_checked
#print axioms upperExcept132To134_band23_checked
#print axioms upperExcept132To134_band24_checked
#print axioms upperExcept132To134_band25_checked
#print axioms upperExcept132To134_band26_checked
#print axioms upperExcept132To134_band27_checked
end Nuttall
