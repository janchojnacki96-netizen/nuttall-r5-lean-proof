import Nuttall.MomentSchurPhasePairDifference
import Mathlib.Algebra.BigOperators.Field

namespace Nuttall

open scoped BigOperators Classical

/-- Within each fiber the imbalance is centered. Its second moment,
with the constant tableau weight included, is bounded by the quadratic
in the fixed total number of occurrences of the two letters. -/
theorem schurAdjacentFiber_weighted_variance {n m : ℕ} {shape : Fin n → ℕ}
    (hs : Antitone shape) {F : SchurCell shape → Fin m}
    (hF : SchurSemistandard shape F) {k : ℕ} (hk : k+1<m)
    (x : Fin m → ℝ) (hx₀ : ∀ a, 0≤x a) (hx : x ⟨k,by omega⟩=x ⟨k+1,hk⟩) :
    let d (i : Fin n) := (schurFreeAdjacentRow F k i).card
    let G (u : ∀ i, Fin (d i+1)) := (schurAdjacentFiberEquivCuts hs hF hk u).val
    let Z : ℝ := (schurCountLetter F k:ℝ)+(schurCountLetter F (k+1):ℝ)
    (∑ u, (∏ p, x (G u p))*((schurCountLetter (G u) k:ℝ)-(schurCountLetter (G u) (k+1):ℝ))^2)
      ≤ (∑ u, ∏ p, x (G u p))*((Z^2+2*Z)/3) := by
  dsimp only
  let d (i : Fin n) := (schurFreeAdjacentRow F k i).card
  let Z : ℝ := (schurCountLetter F k:ℝ)+(schurCountLetter F (k+1):ℝ)
  let W : ℝ := ∏ p, x (F p)
  let S : ℝ := ∑ i, (d i:ℝ)
  let β := ∀ i, Fin (d i+1)
  have w (u : β) : (∏ p, x ((schurAdjacentFiberEquivCuts hs hF hk u).val p)) = W :=
    schurAdjacentFiber_constant_weight hk _ x hx
  have E (u : β) :
      (schurCountLetter (schurAdjacentFiberEquivCuts hs hF hk u).val k:ℝ) -
        (schurCountLetter (schurAdjacentFiberEquivCuts hs hF hk u).val (k+1):ℝ) =
      phaseCutsTotal d u := schurAdjacentFiber_difference_eq_cuts hs hF hk u
  change (∑ u : β, (∏ p, x ((schurAdjacentFiberEquivCuts hs hF hk u).val p)) *
      ((schurCountLetter (schurAdjacentFiberEquivCuts hs hF hk u).val k:ℝ) -
        (schurCountLetter (schurAdjacentFiberEquivCuts hs hF hk u).val (k+1):ℝ))^2)
    ≤ (∑ u : β, ∏ p, x ((schurAdjacentFiberEquivCuts hs hF hk u).val p))*((Z^2+2*Z)/3)
  simp_rw [w,E,← Finset.mul_sum]
  rw [(phaseCutsTotal_moments n d).2,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hW : 0≤W := Finset.prod_nonneg (fun _ _ => hx₀ _)
  have hS : 0≤S := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hSZ : S≤Z := by
    unfold S Z d
    exact_mod_cast schurAdjacent_freeCount_le_total F k
  have hd (i : Fin n) : (d i:ℝ)≤S :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg (d j)) (Finset.mem_univ i)
  have hpoly :
      (∑ i, (d i:ℝ)*((d i:ℝ)+2)/3) ≤ (Z^2+2*Z)/3 := by
    calc
      _ ≤ ∑ i, (d i:ℝ)*(S+2)/3 := by
        apply Finset.sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_left (hd i) _) (Nat.cast_nonneg _))
          (by norm_num)
      _ = S*(S+2)/3 := by rw [← Finset.sum_div,← Finset.sum_mul]
      _ ≤ _ := by gcongr <;> nlinarith [sq_nonneg (Z-S)]
  rw [← mul_assoc, mul_comm (Fintype.card β:ℝ) W]
  exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hW (Nat.cast_nonneg _))

#print axioms schurAdjacentFiber_weighted_variance

end Nuttall
