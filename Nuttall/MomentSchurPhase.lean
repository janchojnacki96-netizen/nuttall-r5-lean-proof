import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Nuttall

open scoped BigOperators

/-- A symmetry of the finite weighted law cancels an observable
which changes sign under the symmetry. The Schur phase calculation uses
this when exactly one conjugate pair is swapped. -/
theorem finite_weighted_odd_sum_eq_zero {α : Type*} (s : Finset α)
    (w f : α → ℝ) (e : α ≃ α)
    (hs : ∀ a, a ∈ s ↔ e a ∈ s) (hw : ∀ a ∈ s, w (e a) = w a)
    (hf : ∀ a ∈ s, f (e a) = -f a) :
    ∑ a ∈ s, w a*f a = 0 := by
  have H : (∑ a ∈ s, w a*f a) = ∑ a ∈ s, -(w a*f a) := by
    refine Finset.sum_equiv e hs ?_
    intro a ha
    rw [hw a ha,hf a ha]
    ring
  rw [Finset.sum_neg_distrib] at H
  linarith

/-- In a normalized finite weighted law, the real part of the mean
complex phase is bounded below by the second moment. -/
theorem finite_cos_mean_ge {α : Type*} (s : Finset α)
    (w θ : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hnorm : ∑ a ∈ s, w a = 1) :
    1-(∑ a ∈ s, w a*(θ a)^2)/2 ≤ ∑ a ∈ s, w a*Real.cos (θ a) := by
  have H : (∑ a ∈ s, w a*(1-(θ a)^2/2)) ≤ ∑ a ∈ s, w a*Real.cos (θ a) :=
    Finset.sum_le_sum (fun a ha =>
      mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hw a ha))
  have E : (∑ a ∈ s, w a*(1-(θ a)^2/2)) = 1-(∑ a ∈ s, w a*(θ a)^2)/2 := by
    simp_rw [mul_sub,mul_one,← mul_div_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_div,hnorm]
  rwa [E] at H

/-- Orthogonal signed pair-differences contribute only diagonal terms
to the phase variance. This uses exactly the vanishing mixed moments,
not independence of those differences after conditioning. -/
theorem finite_phase_square_sum {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (t : Finset ι) (w : α → ℝ) (x : ι → α → ℝ)
    (hzero : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∑ a ∈ s, w a*x i a*x j a = 0) :
    (∑ a ∈ s, w a*(∑ i ∈ t, x i a)^2) =
      ∑ i ∈ t, ∑ a ∈ s, w a*(x i a)^2 := by
  calc
    _ = ∑ a ∈ s, ∑ i ∈ t, ∑ j ∈ t, w a*x i a*x j a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← mul_assoc,Finset.mul_sum]
    _ = ∑ i ∈ t, ∑ j ∈ t, ∑ a ∈ s, w a*x i a*x j a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i (fun j hj hji => hzero i hi j hj (Ne.symm hji))
        (fun h => False.elim (h hi))]
      apply Finset.sum_congr rfl
      intro a ha
      ring

#print axioms finite_weighted_odd_sum_eq_zero
#print axioms finite_phase_square_sum
#print axioms finite_cos_mean_ge

end Nuttall
