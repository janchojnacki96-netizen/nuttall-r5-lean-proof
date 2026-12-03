import Nuttall.FourierWitnessAliasBounds
import Mathlib.Analysis.SpecificLimits.Basic

namespace Nuttall

open scoped BigOperators

private theorem finite_index_geometric_tail (F : Finset ℤ) {q : ℝ} (h₀ : 0≤q)
    (h₁ : q<1) (L : ℕ) (hL : ∀ m ∈ F, L≤m.natAbs)
    (hinj : Set.InjOn Int.natAbs (↑F : Set ℤ)) :
    (∑ m∈F,q^m.natAbs) ≤ q^L/(1-q) := by
  let G := F.image (fun m => m.natAbs-L)
  have he : (∑ m∈F,q^m.natAbs) = ∑ j∈G,q^(L+j) := by
    rw [show G = F.image (fun m => m.natAbs-L) from rfl,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.add_sub_of_le (hL m hm)]
    · intro a ha b hb hz
      apply hinj ha hb
      change a.natAbs - L = b.natAbs - L at hz
      have ha' : L ≤ a.natAbs := hL a ha
      have hb' : L ≤ b.natAbs := hL b hb
      omega
  rw [he]
  simp only [pow_add,← Finset.mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h₀ _)
  rw [← tsum_geometric_of_lt_one h₀ h₁]
  exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum G
    (fun j _ => pow_nonneg h₀ j)

theorem finite_geometric_tail_int (F : Finset ℤ) {q : ℝ} (h₀ : 0≤q) (h₁ : q<1)
    (L : ℕ) (hL : ∀ m ∈ F, L≤m.natAbs) :
    (∑ m∈F,q^m.natAbs) ≤ 2*q^L/(1-q) := by
  classical
  let p (x : ℤ) := 0 ≤ x
  have H (b : Bool) : (∑ m∈F.filter (fun m => if b then p m else ¬p m),q^m.natAbs) ≤ q^L/(1-q) := by
    apply finite_index_geometric_tail _ h₀ h₁ L
    · intro m hm
      exact hL m (Finset.mem_filter.mp hm).1
    · intro a ha b' hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rcases Int.natAbs_eq_natAbs_iff.mp he with h | h
      · exact h
      · cases b <;> simp [p] at ha' hb' <;> omega
  have hp := H true
  have hn := H false
  simp only [if_true, Bool.false_eq_true, if_false] at hp hn
  rw [← Finset.sum_filter_add_sum_filter_not F p]
  calc
    _ ≤ q^L/(1-q)+q^L/(1-q) := add_le_add hp hn
    _ = _ := by ring

/-- Uniform exponential tail for all noncentral frequencies of an alias. -/
theorem finite_geometric_alias_tail {N : ℕ} {k : ℤ} (hk : 2*|k| < (N:ℤ))
    {F : Finset ℤ} (c : ℤ → ℂ) {q C : ℝ} (h₀ : 0≤q) (h₁ : q<1) (hC : 0≤C)
    (hc : ∀ m∈F, ‖c m‖ ≤ C*q^m.natAbs) :
    (∑ m∈F.erase k, if (N:ℤ) ∣ m-k then ‖c m‖ else 0) ≤
      C*(2*q^(N/2)/(1-q)) := by
  classical
  let G := (F.erase k).filter (fun m => (N:ℤ) ∣ m-k)
  rw [← Finset.sum_filter]
  change (∑ m∈G, ‖c m‖) ≤ _
  calc
    _ ≤ ∑ m∈G, C*q^m.natAbs := Finset.sum_le_sum fun m hm =>
      hc m (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).2
    _ = C*(∑ m∈G,q^m.natAbs) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_geometric_tail_int G h₀ h₁ _ (fun m hm => by
      have h := alias_index_outside_band (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1
        hk (Finset.mem_filter.mp hm).2
      rw [← Int.natCast_natAbs] at h
      omega)) hC

#print axioms finite_geometric_alias_tail

end Nuttall
