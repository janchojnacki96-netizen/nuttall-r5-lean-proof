import Nuttall.MomentSchurPhaseConditionedEquiv
import Nuttall.MomentSchurPhasePolarWeights

namespace Nuttall

open scoped BigOperators

theorem schurPhaseConditionedBox_content {n m L r : ℕ} (hn : n≤L+1)
    (u : SchurPhaseConditionedBox (m:=m) hn r) (j : Fin m) :
    schurCountLetter (schurPhaseConditionedBox_equiv_pairs hn r u).val.2.2.val j.val =
      ∑ i : Fin n, (u.val (i,j)).val :=
  schurCauchyPair_col_content hn (schurPhaseBoxMatrix u.val) j

theorem schurPhaseConditionedBox_pair_total {n m L r : ℕ} (hn : n≤L+1)
    (u : SchurPhaseConditionedBox (m:=m) hn r) (a b : Fin m) :
    let G := (schurPhaseConditionedBox_equiv_pairs hn r u).val.2.2.val
    schurPhaseBoxTotal a b u.val =
      (schurCountLetter G a.val:ℝ)+(schurCountLetter G b.val:ℝ) := by
  dsimp only
  rw [schurPhaseConditionedBox_content,schurPhaseConditionedBox_content]
  unfold schurPhaseBoxTotal
  simp only [Nat.cast_sum,Finset.sum_add_distrib]

/-- Column sums and letter counts give the same total matrix angle,
provided that the angle of a cell parameter depends only on its column. -/
theorem schurPhaseConditionedBox_angle {n m L r : ℕ} (hn : n≤L+1)
    (z : Fin n × Fin m → ℂ) (θ : Fin m → ℝ)
    (hz : ∀ p, (z p).arg=θ p.2)
    (u : SchurPhaseConditionedBox (m:=m) hn r) :
    phasePolarAngle z (fun p => (u.val p).val) =
      ∑ j : Fin m, (schurCountLetter (schurPhaseConditionedBox_equiv_pairs hn r u).val.2.2.val j.val:ℝ)*θ j := by
  unfold phasePolarAngle
  simp_rw [hz,schurPhaseConditionedBox_content,Nat.cast_sum,Finset.sum_mul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]

#print axioms schurPhaseConditionedBox_content
#print axioms schurPhaseConditionedBox_pair_total
#print axioms schurPhaseConditionedBox_angle

end Nuttall
