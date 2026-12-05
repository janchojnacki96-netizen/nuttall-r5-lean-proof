import Nuttall.PointWitnessRank142ReplayToOrigin
import Nuttall.WitnessRank142OriginFoldedActual
import Nuttall.WitnessRank142OriginIntegralBudget
import Nuttall.WitnessRank142ReplayBudget

namespace Nuttall

open scoped BigOperators
open MeasureTheory Set

/-- All analytic contributions and their archive alignment are explicit.
The only remaining premise is the bound for the independently replayed
array against the ideal finite quantity at each positive moment. -/
theorem pointWitness142_of_origin_arithmetic
    (harithmetic : ∀ s : ℕ, s < 196 →
      |((witness142IndependentReplay[196-1-s]?.getD 0:ℤ):ℝ)/(2:ℝ)^5000 -
        ∑ j ∈ Finset.range 16384, rank142OriginFoldedTerm W5.Phi rank142OriginIdealW s j| ≤
          (2:ℝ)^66/(2:ℝ)^5000*Real.exp 832) :
    (∀ p : ℕ, p ≤ 141 → 0 < kernelMinorSign p * wronskian (psi 196) p 0) ∧
    kernelMinorSign 142 * wronskian (psi 196) 142 0 < 0 ∧
    ((197 : ℕ):ℕ∞) ≤ kernelIntegrationOrder 142 := by
  apply pointWitness142_of_origin_replay
  intro a ha
  let s := 195-a
  have hs : s<196 := by dsimp [s]; omega
  have hidx : 196-1-s=a := by dsimp [s]; omega
  have hi := rank142_origin_integral_and_alias phi_even_direct s
  have hf := rank142_origin_folded_actual phi_even_direct s
  have hr := (harithmetic s hs).trans rank142_arithmetic_dyadic
  rw [hidx] at hr
  exact rank142_replay_radius hi.1 hi.2 hf hr

#print axioms pointWitness142_of_origin_arithmetic

end Nuttall
