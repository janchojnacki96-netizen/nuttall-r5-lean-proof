import Nuttall.PointWitnessArithmeticCompact

namespace Nuttall

private def arithmeticWitness500DyadicInput : String :=
  include_str "../papers/linear-bounds/lean-witness-data/witness-compact-r500-m767.txt"

def arithmeticWitness500Dyadic : PointWitnessArithmeticData :=
  (PointWitnessArithmeticCompact.decode arithmeticWitness500DyadicInput).getD ⟨0,0,#[],#[],0,0,0⟩

end Nuttall
