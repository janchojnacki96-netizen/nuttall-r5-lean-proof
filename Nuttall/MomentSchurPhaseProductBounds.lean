import Nuttall.MomentSchurPhaseProductMoments
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

theorem phaseProductWeight_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (hp : ∀ i, ∑ k, p i k=1) (f : ι → κ → ℝ) (a : ι → ℝ)
    (ha : ∀ i, ∑ k, p i k * f i k ≤ a i) :
    (∑ u : ι → κ, phaseProductWeight p u * (∑ i, f i (u i))) ≤ ∑ i, a i := by
  calc
    _ = ∑ i : ι, ∑ u : ι → κ, phaseProductWeight p u * f i (u i) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ i : ι, ∑ k, p i k * f i k := by
      exact Finset.sum_congr rfl fun i _ => phaseProductWeight_mean p hp i (f i)
    _ ≤ _ := Finset.sum_le_sum fun i _ => ha i

/-- Compare the normalized finite-box product moment to independent
full moments one coordinate at a time; no estimate on the variance
of a truncated law is needed. -/
theorem phaseProductWeight_sq_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (hp : ∀ i, ∑ k, p i k=1) (f : ι → κ → ℝ)
    (hp₀ : ∀ i k, 0≤p i k) (hf₀ : ∀ i k, 0≤f i k)
    (a v : ι → ℝ)
    (ha : ∀ i, ∑ k, p i k * f i k ≤ a i)
    (hv : ∀ i, ∑ k, p i k * (f i k)^2 ≤ (a i)^2 + v i) :
    (∑ u : ι → κ, phaseProductWeight p u * (∑ i, f i (u i))^2) ≤
      (∑ i, a i)^2 + ∑ i, v i := by
  have H (i : ι) : 0 ≤ ∑ k, p i k * f i k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp₀ i k) (hf₀ i k)
  have ha₀ (i : ι) : 0 ≤ a i := (H i).trans (ha i)
  rw [phaseProductWeight_sq_sum p hp f]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, if i=j then (a i)^2 + v i else a i*a j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i=j
      · simpa only [if_pos h] using hv i
      · simpa only [if_neg h] using mul_le_mul (ha i) (ha j) (H j) (ha₀ i)
    _ = ∑ i : ι, ∑ j : ι, (a i*a j + (if i=j then v i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j
      · subst j
        simp [pow_two]
      · simp only [if_neg h,add_zero]
    _ = _ := by
      have Hj (i : ι) : (∑ j : ι, if i=j then v i else 0) = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · simp
      simp_rw [Finset.sum_add_distrib, Hj, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

#print axioms phaseProductWeight_sum_le
#print axioms phaseProductWeight_sq_sum_le

end Nuttall
