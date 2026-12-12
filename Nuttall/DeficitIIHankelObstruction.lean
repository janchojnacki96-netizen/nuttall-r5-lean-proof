import Nuttall.WronskianObstruction

namespace Nuttall

/-- Tempo.tex §2: a negative signed Hankel jet at a positive point
excludes weak RR at that rank and the same integration level.
The existing obstruction theorem already proves the stronger statement
for every r ≥ p and t ≥ 0 using equal-step forward differences and
`contDiff_psi`. No new persistence lemma is needed here. -/
theorem deficitII_not_reverseSignRegular_of_negative_wronskian
    {m p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t)
    (hneg : kernelMinorSign p * wronskian (psi m) p t < 0) :
    ¬ reverseSignRegular (psi m) p :=
  not_reverseSignRegular_psi_of_negative_wronskian hp le_rfl ht.le hneg

#print axioms deficitII_not_reverseSignRegular_of_negative_wronskian

end Nuttall
