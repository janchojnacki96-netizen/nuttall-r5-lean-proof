import Nuttall.PointWitnessArithmeticProduct

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

private def checkProduct (d : PointWitnessArithmeticData)
    (P : Fin d.dimension → Fin d.dimension → ℤ) (firstIncorrect : ℕ) : Bool :=
  decide (0 < d.scale) &&
  ((List.finRange d.dimension).all fun i =>
    decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ)) &&
    ((List.finRange d.dimension).all fun j =>
      if j < i then decide (|P i j| ≤ (d.residualBound:ℤ)) else true) &&
    decide ((d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |P i i*d.c i i|) &&
    decide ((0 < P i i*d.c i i) ↔ ((i.val%2=0) ↔ (i.val+1≠firstIncorrect))))

/-- Guard against carry, compute packed entries, then check exactly the
same residual, margin and signs as the elementary matrix product checker. -/
def checkPacked (d : PointWitnessArithmeticData) (half V firstIncorrect : ℕ) : Bool :=
  decide (d.rowBound*V < half) &&
  (List.range (2*d.dimension-1)).all (fun j => decide (|d.hankelCoeff j| ≤ (V:ℤ))) &&
  (List.finRange d.dimension).all (fun i =>
    decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ))) &&
  (let rows := d.packedRows half; d.checkProduct (d.packedEntry rows) firstIncorrect)

theorem check_of_checkPacked (d : PointWitnessArithmeticData) {half V q : ℕ}
    (h : d.checkPacked half V q = true) : d.check q = true := by
  simp only [checkPacked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhalf,hV⟩,hrow⟩,hC⟩ := h
  have H (i j : Fin d.dimension) :
      d.packedEntry (d.packedRows half) i j = d.f i j := by
    refine d.packedRows_entry_eq hhalf (fun i => ?_) (fun k hk => ?_) i j
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp hrow i (List.mem_finRange i))
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp hV k (List.mem_range.mpr hk))
  change d.checkProduct (d.packedEntry (d.packedRows half)) q = true at hC
  have heq : d.packedEntry (d.packedRows half) = d.f := funext fun i => funext (H i)
  rw [heq] at hC
  exact hC

#print axioms check_of_checkPacked

end Nuttall.PointWitnessArithmeticData
