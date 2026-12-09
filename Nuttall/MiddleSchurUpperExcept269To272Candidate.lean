import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept269To272 : MiddleSchurFineGroupData :=
  ⟨269,272,184,39,#[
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
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[⟨15706762563,15734877459,-136149,272704,-137940⟩, ⟨15678797840,15706762566,-86535,274153,-88115⟩, ⟨15650981955,15678797843,-210301,187437,-212043⟩, ⟨15623313591,15650981958,-305519,225433,-307844⟩],
    #[⟨15816220597,15843616616,-11849,158655,-12596⟩, ⟨15788966207,15816220600,-54991,265128,-56393⟩, ⟨15761852227,15788966210,-61683,251932,-63057⟩, ⟨15734877456,15761852230,-304055,311618,-306751⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept269To272_coarse_checked :
    ((List.range' 2 (39-1)).filter (fun j => !(([38,39] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 269 272 j (schurCoarseCache 269)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept269To272_band38_checked : upperExcept269To272.fastBand 38 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept269To272_band39_checked : upperExcept269To272.fastBand 39 = true := by native_decide

#print axioms upperExcept269To272_coarse_checked
#print axioms upperExcept269To272_band38_checked
#print axioms upperExcept269To272_band39_checked
end Nuttall
