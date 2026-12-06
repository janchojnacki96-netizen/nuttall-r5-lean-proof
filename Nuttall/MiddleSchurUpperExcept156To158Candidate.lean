import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept156To158 : MiddleSchurFineGroupData :=
  ⟨156,158,169,29,#[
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
    #[⟨13780501403,13824966399,-67937,108406,-68710⟩, ⟨13736462704,13780501406,-255477,188628,-257422⟩, ⟨13692843531,13736462707,-205118,201833,-206900⟩, ⟨13649637265,13692843534,-335886,159261,-338054⟩],
    #[⟨13950728483,13993418080,-130940,78256,-131856⟩, ⟨13908427220,13950728486,-29337,74246,-29791⟩, ⟨13866508434,13908427223,-98832,100250,-99704⟩, ⟨13824966396,13866508437,-197077,189267,-198769⟩],
    #[⟨14114460621,14155511554,-236222,36414,-237416⟩, ⟨14073764775,14114460624,-232545,50536,-233785⟩, ⟨14033418923,14073764778,-216217,177424,-217941⟩, ⟨13993418077,14033418926,-336583,283899,-339300⟩],
    #[⟨14272175637,14311709396,-103211,72543,-103981⟩, ⟨14232967698,14272175640,-192489,64146,-193613⟩, ⟨14194081124,14232967701,-235082,71800,-236426⟩, ⟨14155511551,14194081127,-317696,124490,-319633⟩],
    #[⟨14424300449,14462425467,-73449,84983,-74143⟩, ⟨14386475361,14424300452,-84306,12393,-84730⟩, ⟨14348946290,14386475364,-128394,83312,-129321⟩, ⟨14311709393,14348946293,-276104,239673,-278363⟩],
    #[⟨14571218060,14608031523,-26303,95792,-26838⟩, ⟨14534681524,14571218063,-27159,94696,-27693⟩, ⟨14498418457,14534681527,-83361,121974,-84261⟩, ⟨14462425464,14498418460,-249703,190589,-251631⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_coarse_checked :
    ((List.range' 2 (29-1)).filter (fun j => !(([24,25,26,27,28,29] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 156 158 j (schurCoarseCache 156)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band24_checked : upperExcept156To158.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band25_checked : upperExcept156To158.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band26_checked : upperExcept156To158.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band27_checked : upperExcept156To158.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band28_checked : upperExcept156To158.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept156To158_band29_checked : upperExcept156To158.fastBand 29 = true := by native_decide

#print axioms upperExcept156To158_coarse_checked
#print axioms upperExcept156To158_band24_checked
#print axioms upperExcept156To158_band25_checked
#print axioms upperExcept156To158_band26_checked
#print axioms upperExcept156To158_band27_checked
#print axioms upperExcept156To158_band28_checked
#print axioms upperExcept156To158_band29_checked
end Nuttall
