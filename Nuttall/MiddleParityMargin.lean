import Nuttall.MiddleParityRows

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Apply the exact replay to the same rank and cutoff used by the
analytic outer-slice theorem. The deficit threshold is part of the proof. -/
theorem middleParityMargin_of_all_rows
    (hall : middleParityRows.all MiddleParityRow.check = true)
    {r p k : ℕ} (hr : 33 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    {tail : FiniteSliceCutoff × ℕ} (ht : tail ∈ middlePreciseSliceCutoffs)
    (ht₁ : tail.1.firstRank ≤ r) (ht₂ : r ≤ tail.1.lastRank)
    (hdef : (if r < 650 then 1 else 0) ≤ 2*r-p-k)
    {u : ℝ} (hu : 0 < u) (hub : u ≤ tail.1.cutoff) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  obtain ⟨row,hmem,hcov,hR,hLast,hbase⟩ := exists_middleParityRow ht ht₁ ht₂
  have hc := List.all_eq_true.mp hall row hmem
  have hdef' : row.baseDeficit ≤ 2*r-p-k := by rwa [hbase]
  exact row.margin_of_check hc hR hcov hLast (by omega) hk hkp hpr hdef' hu hub

#print axioms middleParityMargin_of_all_rows

end Nuttall
