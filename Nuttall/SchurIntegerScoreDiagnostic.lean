import Nuttall.SchurIntegerTest

namespace Nuttall

/-- Required signed Legendre lower bound in the integer comparison.
Meaningful only when the two unsigned slacks are strictly positive. -/
def SchurScoreUnits.requiredLegendre (s : SchurScoreUnits) : ℤ :=
  (s.uOverN : ℤ) + s.correction - s.scale +
    ((s.coupling : ℤ) + s.firstCoupling)^2 / s.gapUnits + 1

def SchurScoreUnits.diagnostic (s : SchurScoreUnits) : ℤ × ℤ × ℤ :=
  ((s.scale : ℤ) - s.firstError - s.correction - s.opposite,
    s.gapUnits, s.requiredLegendre - s.lowerLegendre)

/-- After the unsigned conditions, the last strict integer inequality
is exactly a closed lower threshold on the Legendre contribution. -/
theorem SchurScoreUnits.check_iff_requiredLegendre (s : SchurScoreUnits)
    (hD : 0 < s.scale)
    (hO : s.firstError+s.correction+s.opposite < s.scale)
    (hP : s.firstError+s.correction+s.sameOther < s.scale) :
    s.check = true ↔ s.requiredLegendre ≤ s.lowerLegendre := by
  let G := s.gapUnits
  let C := (s.coupling : ℤ) + s.firstCoupling
  let W := (s.uOverN : ℤ) + s.correction
  let D := (s.scale : ℤ)
  let L := s.lowerLegendre
  have hG : 0 < G := by dsimp [G,SchurScoreUnits.gapUnits]; omega
  have he : (W-L)*G+C^2 < D*G ↔ C^2 < (D-W+L)*G := by
    simp only [sub_mul, add_mul]
    omega
  have hd : C^2 / G < D-W+L ↔ C^2 < (D-W+L)*G :=
    Int.ediv_lt_iff_lt_mul hG
  simp only [SchurScoreUnits.check,decide_eq_true_eq,hD,hO,hP,true_and]
  change ((W-L)*G+C^2 < D*G) ↔ W-D+C^2/G+1 ≤ L
  rw [he,← hd]
  omega

#print axioms SchurScoreUnits.check_iff_requiredLegendre
end Nuttall
