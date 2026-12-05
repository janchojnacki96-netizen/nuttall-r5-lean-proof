import Nuttall.MomentSchurPhaseFirstRow
import Nuttall.MomentSchurProductCorrelation

namespace Nuttall

open scoped BigOperators

/-- View the finite box of nonnegative integer matrices as a finite
product indexed by row-column pairs. -/
def schurPhaseBoxMatrix {n m K : ℕ} (u : Fin n × Fin m → Fin (K+1)) :
    Fin n → Fin m → ℕ :=
  fun i j => (u (i,j)).val

theorem schurPhaseBoxMatrix_mono (n m K : ℕ) :
    Monotone (@schurPhaseBoxMatrix n m K) := by
  intro u v h i j
  exact h (i,j)

noncomputable def schurPhaseBoxTotal {n m K : ℕ} (a b : Fin m)
    (u : Fin n × Fin m → Fin (K+1)) : ℝ :=
  ∑ i : Fin n, (((u (i,a)).val : ℝ) + ((u (i,b)).val : ℝ))

theorem schurPhaseBoxTotal_mono {n m K : ℕ} (a b : Fin m) :
    Monotone (@schurPhaseBoxTotal n m K a b) := by
  intro u v h
  unfold schurPhaseBoxTotal
  apply Finset.sum_le_sum
  intro i _
  have ha : (u (i,a)).val ≤ (v (i,a)).val := h (i,a)
  have hb : (u (i,b)).val ≤ (v (i,b)).val := h (i,b)
  exact add_le_add (by exact_mod_cast ha) (by exact_mod_cast hb)

theorem schurPhaseBoxTotal_nonneg {n m K : ℕ} (a b : Fin m)
    (u : Fin n × Fin m → Fin (K+1)) : 0 ≤ schurPhaseBoxTotal a b u := by
  unfold schurPhaseBoxTotal
  exact Finset.sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Finite product weights already give the required nonpositive
covariance of Z²+2Z with fitting the rectangle. The weights may be
unnormalized; the conclusion has no division by a conditional mass. -/
theorem schurPhaseBox_pair_total_covariance {n m L K : ℕ} (hn : n ≤ L+1)
    (r : ℕ) (a b : Fin m) (q : Fin n × Fin m → ℝ) (hq : ∀ p, 0 ≤ q p) :
    let E (u : Fin n × Fin m → Fin (K+1)) :=
      if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k ≤ r
        then (1:ℝ) else 0
    let Z (u : Fin n × Fin m → Fin (K+1)) := schurPhaseBoxTotal a b u
    let μ (u : Fin n × Fin m → Fin (K+1)) := ∏ p, q p ^ (u p).val
    (∑ u, μ u) * (∑ u, μ u * ((Z u ^ 2 + 2 * Z u) * E u)) ≤
      (∑ u, μ u * (Z u ^ 2 + 2 * Z u)) * (∑ u, μ u * E u) := by
  classical
  dsimp only
  apply schur_product_antitone_covariance (ι:=Fin n × Fin m) (κ:=Fin (K+1))
    (fun p t => q p ^ t.val) (fun p t => pow_nonneg (hq p) t.val)
  · intro u v huv
    have H := schurPhaseBoxTotal_mono (K:=K) a b huv
    have H₀ := schurPhaseBoxTotal_nonneg a b u
    have H₂ := pow_le_pow_left₀ H₀ H 2
    exact add_le_add H₂ (mul_le_mul_of_nonneg_left H (by norm_num))
  · intro u
    have H := schurPhaseBoxTotal_nonneg a b u
    positivity
  · exact (schurGrowth_rectangleEvent_antitone hn r).comp_monotone
      (schurPhaseBoxMatrix_mono n m K)
  · intro u
    split_ifs <;> norm_num

#print axioms schurPhaseBox_pair_total_covariance

end Nuttall
