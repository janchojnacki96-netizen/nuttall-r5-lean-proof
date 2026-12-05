import Nuttall.MomentSchurPhaseBoxConditionalMoment
import Nuttall.MomentSchurPhaseBoxTotalBudget
import Mathlib.Algebra.BigOperators.Field

namespace Nuttall

open scoped BigOperators Classical

private def phaseBoxPairIndex {n m : ℕ} (a b : Fin m) : Finset (Fin n × Fin m) :=
  Finset.univ.product {a,b}

private theorem phaseBoxPairIndex_sum {n m : ℕ} {a b : Fin m} (hab : a≠b)
    (F : Fin n × Fin m → ℝ) :
    (∑ p ∈ phaseBoxPairIndex (n:=n) a b, F p) = ∑ i : Fin n, (F (i,a)+F (i,b)) := by
  calc
    _ = ∑ i : Fin n, ∑ j ∈ ({a,b}:Finset (Fin m)), F (i,j) :=
      Finset.sum_product (Finset.univ : Finset (Fin n)) ({a,b} : Finset (Fin m)) F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [hab]

/-- At one conjugate pair, compare the conditional box moment to the
full geometric budget using the actual two-column coordinate sum. -/
theorem schurPhaseBox_pairQ_le {n m L K : ℕ} (hn : n≤L+1)
    (r : ℕ) {a b : Fin m} (hab : a≠b)
    (q : Fin n × Fin m → ℝ) (hq₀ : ∀ p, 0≤q p) (hq₁ : ∀ p, q p<1)
    (A : Fin n → ℝ) {α : ℝ} (hα₀ : 0≤α) (hα : α<1)
    (hqa : ∀ i, q (i,a)≤α ∧ q (i,b)≤α)
    (hA : ∀ i, q (i,a)≤A i ∧ q (i,b)≤A i) :
    let E (u : Fin n × Fin m → Fin (K+1)) :=
      if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
        then (1:ℝ) else 0
    let Z (u : Fin n × Fin m → Fin (K+1)) := schurPhaseBoxTotal a b u
    let p (i : Fin n × Fin m) := @phaseBoxGeometricLaw (q i) K
    let w (u : Fin n × Fin m → Fin (K+1)) := phaseProductWeight p u
    let x := ∑ i, A i
    (∑ u, w u*((Z u^2+2*Z u)*E u)) ≤
      (∑ u, w u*E u)*((4*x^2+6*x)/(1-α)^2) := by
  dsimp only
  let T := phaseBoxPairIndex (n:=n) a b
  let x := ∑ i, A i
  have hx : 0≤x := Finset.sum_nonneg fun i _ => (hq₀ (i,a)).trans (hA i).1
  have hs : 0<1-α := sub_pos.mpr hα
  have hs₁ : 1-α≤1 := sub_le_self _ hα₀
  have hm (i : Fin n) :=
    schurGeometricMoments_le_of_ratio (hq₀ (i,a)) (hqa i).1 hα (hA i).1
  have hn' (i : Fin n) :=
    schurGeometricMoments_le_of_ratio (hq₀ (i,b)) (hqa i).2 hα (hA i).2
  have Hm : (∑ i∈T, q i/(1-q i))≤2*x/(1-α) := by
    change (∑ i∈phaseBoxPairIndex (n:=n) a b, q i/(1-q i))≤_
    rw [phaseBoxPairIndex_sum hab]
    calc
      _ ≤ ∑ i, (A i/(1-α)+A i/(1-α)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hm i).1 (hn' i).1
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_div,x]; ring
  have Hv : (∑ i∈T, q i/(1-q i)^2)≤2*x/(1-α)^2 := by
    change (∑ i∈phaseBoxPairIndex (n:=n) a b, q i/(1-q i)^2)≤_
    rw [phaseBoxPairIndex_sum hab]
    calc
      _ ≤ ∑ i, (A i/(1-α)^2+A i/(1-α)^2) :=
        Finset.sum_le_sum fun i _ => add_le_add (hm i).2 (hn' i).2
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_div,x]; ring
  have HJ := phaseBox_total_budget T q K hq₀ hq₁ hx hs hs₁ Hm Hv
  dsimp only at HJ
  have HZ (u : Fin n × Fin m → Fin (K+1)) :
      (∑ i∈T, ((u i).val:ℝ))=schurPhaseBoxTotal a b u := phaseBoxPairIndex_sum hab _
  simp_rw [HZ] at HJ
  refine (schurPhaseBox_conditionalMoment_le (K:=K) hn r a b q hq₀ hq₁).trans ?_
  apply mul_le_mul_of_nonneg_left HJ
  apply Finset.sum_nonneg
  intro u _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => phaseBoxGeometricLaw_nonneg (hq₀ i) (u i))
  · dsimp only
    split_ifs <;> norm_num

#print axioms schurPhaseBox_pairQ_le

end Nuttall
