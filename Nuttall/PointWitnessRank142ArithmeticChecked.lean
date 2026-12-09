import Nuttall.PointWitnessArithmeticCheck
import Nuttall.PointWitnessArithmeticCompact

namespace Nuttall

private def arithmeticWitness142Input : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-compact-r142-m196.txt"

def arithmeticWitness142 : PointWitnessArithmeticData :=
  (PointWitnessArithmeticCompact.decode arithmeticWitness142Input).getD ⟨0,0,#[],#[],0,0,0⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmeticWitness142_packed :
    arithmeticWitness142.dimension = 142 ∧
      arithmeticWitness142.checkPacked (2^11399) (2^5704) 142 = true := by native_decide

theorem arithmeticWitness142_checked : arithmeticWitness142.check 142 = true :=
  arithmeticWitness142.check_of_checkPacked arithmeticWitness142_packed.2

#print axioms arithmeticWitness142_checked

end Nuttall
