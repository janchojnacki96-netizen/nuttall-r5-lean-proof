import Nuttall.ShiftParityLayerScore

namespace Nuttall

open scoped BigOperators

/-- Cache the current power, geometric partial sum, and completed
contribution in one pass. This uses exactly the original rational values. -/
private def parityRatAcc (x : ℚ) (F : ℕ → ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (1,0,0)
  | n+1 =>
      let (p,s,t) := parityRatAcc x F n
      (p*x,s+p,t+p*(2*s+p)*(F n)^2)

private theorem parityRatAcc_eq (x : ℚ) (F : ℕ → ℚ) (m : ℕ) :
    parityRatAcc x F m =
      (x^m,∑ j ∈ Finset.range m,x^j,
        ∑ a ∈ Finset.range m,x^a*(2*(∑ j ∈ Finset.range a,x^j)+x^a)*(F a)^2) := by
  induction m with
  | zero => simp [parityRatAcc]
  | succ m ih =>
    rw [parityRatAcc,ih]
    simp only [pow_succ, Finset.sum_range_succ (n := m)]

/-- Same score as the reference formula, with no quadratic inner
sum and no repeated rational exponentiation. -/
def parityLayerRatScoreFast (m : ℕ) (x : ℚ) (F : ℕ → ℚ) : ℚ :=
  let (p,_,t) := parityRatAcc x F m
  t+2*p/(1-x)^2

theorem parityLayerRatScoreFast_eq (m : ℕ) (x : ℚ) (F : ℕ → ℚ) :
    parityLayerRatScoreFast m x F = parityLayerRatScore m x F := by
  rw [parityLayerRatScoreFast,parityRatAcc_eq]
  rfl

#print axioms parityLayerRatScoreFast_eq

end Nuttall
