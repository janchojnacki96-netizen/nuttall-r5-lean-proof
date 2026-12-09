import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept147To149 : MiddleSchurFineGroupData :=
  ⟨147,149,168,28,#[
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
    #[⟨13603242215,13649637268,-148319,190544,-149803⟩, ⟨13557317062,13603242218,-270636,186719,-272639⟩, ⟨13511853926,13557317065,-247778,247984,-249949⟩, ⟨13466845113,13511853929,-280102,159117,-282026⟩],
    #[⟨13780501403,13824966399,-133081,203987,-134557⟩, ⟨13736462704,13780501406,-92378,111123,-93269⟩, ⟨13692843531,13736462707,-71151,114256,-71963⟩, ⟨13649637265,13692843534,-130053,325372,-132047⟩],
    #[⟨13950728483,13993418080,-7749,178939,-8567⟩, ⟨13908427220,13950728486,24169,172618,23519⟩, ⟨13866508434,13908427223,-22719,169818,-23562⟩, ⟨13824966396,13866508437,-219050,328130,-221446⟩],
    #[⟨14114460621,14155511554,21131,169932,20479⟩, ⟨14073764775,14114460624,59737,157262,59310⟩, ⟨14033418923,14073764778,-27083,189555,-28032⟩, ⟨13993418077,14033418926,-180700,359844,-183067⟩],
    #[⟨14272175637,14311709396,-164378,145254,-165734⟩, ⟨14232967698,14272175640,-204310,143025,-205831⟩, ⟨14194081124,14232967701,-120418,239783,-121996⟩, ⟨14155511551,14194081127,-135187,303576,-137109⟩],
    #[⟨14424300449,14462425467,-170199,-4573,-170925⟩, ⟨14386475361,14424300452,-172520,16433,-173348⟩, ⟨14348946290,14386475364,-175691,-11355,-176411⟩, ⟨14311709393,14348946293,-362540,274205,-365328⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_coarse_checked :
    ((List.range' 2 (28-1)).filter (fun j => !(([23,24,25,26,27,28] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 147 149 j (schurCoarseCache 147)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band23_checked : upperExcept147To149.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band24_checked : upperExcept147To149.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band25_checked : upperExcept147To149.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band26_checked : upperExcept147To149.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band27_checked : upperExcept147To149.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept147To149_band28_checked : upperExcept147To149.fastBand 28 = true := by native_decide

#print axioms upperExcept147To149_coarse_checked
#print axioms upperExcept147To149_band23_checked
#print axioms upperExcept147To149_band24_checked
#print axioms upperExcept147To149_band25_checked
#print axioms upperExcept147To149_band26_checked
#print axioms upperExcept147To149_band27_checked
#print axioms upperExcept147To149_band28_checked
end Nuttall
