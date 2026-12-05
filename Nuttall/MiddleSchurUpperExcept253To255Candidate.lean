import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept253To255 : MiddleSchurFineGroupData :=
  ⟨253,255,182,38,#[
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
    #[⟨15479102028,15508774345,-243511,141071,-245195⟩, ⟨15449599377,15479102031,-184523,123265,-185871⟩, ⟨15420264779,15449599380,-53381,99866,-54052⟩, ⟨15391096644,15420264782,-110038,184042,-111326⟩],
    #[⟨15594441011,15623313594,-129913,-10780,-130435⟩, ⟨15565727915,15594441014,-206216,-2264,-207109⟩, ⟨15537172840,15565727918,-297340,70069,-298949⟩, ⟨15508774342,15537172843,-272755,313456,-275322⟩],
    #[⟨15706762563,15734877459,-176516,105703,-177752⟩, ⟨15678797840,15706762566,-129814,106034,-130847⟩, ⟨15650981955,15678797843,-121818,-12661,-122296⟩, ⟨15623313591,15650981958,-266765,141354,-268552⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept253To255_coarse_checked :
    ((List.range' 2 (38-1)).filter (fun j => !(([36,37,38] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 253 255 j (schurCoarseCache 253)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept253To255_band36_checked : upperExcept253To255.fastBand 36 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept253To255_band37_checked : upperExcept253To255.fastBand 37 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept253To255_band38_checked : upperExcept253To255.fastBand 38 = true := by native_decide

#print axioms upperExcept253To255_coarse_checked
#print axioms upperExcept253To255_band36_checked
#print axioms upperExcept253To255_band37_checked
#print axioms upperExcept253To255_band38_checked
end Nuttall
