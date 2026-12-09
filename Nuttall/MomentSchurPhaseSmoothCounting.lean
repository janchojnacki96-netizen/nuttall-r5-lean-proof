import Nuttall.MomentSchurPhaseFiniteCounting
import Mathlib.Tactic.Linarith

namespace Nuttall

open MeasureTheory Set
open scoped BigOperators

private theorem phaseFiniteWeightedCount_integrable {ι : Type*} (P : Finset ι)
    (γ : ι → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => 2*t*phaseFiniteCountLT P γ t) volume a b := by
  classical
  let f (t : ℝ) := 2*t
  have hf : Continuous f := continuous_const.mul continuous_id
  have H (t : ℝ) : 2*t*phaseFiniteCountLT P γ t =
      ∑ i∈P, (Ioi (γ i)).indicator f t := by
    unfold phaseFiniteCountLT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : γ i<t <;> simp [f,h,Set.indicator_of_mem,Set.indicator_of_notMem]
  simp_rw [H]
  rw [intervalIntegrable_iff]
  apply integrable_finsetSum
  intro i _
  exact (hf.intervalIntegrable a b).def'.indicator measurableSet_Ioi

/-- Turn upper and lower bounds on a finite counting function into
a bound on the actual finite sum of squares. The endpoint count is
inclusive; the integrated lower bound can use the strict count. -/
theorem phaseFiniteMoment_le_of_count_bounds {ι : Type*} (P : Finset ι)
    (γ : ι → ℝ) {L U C : ℝ} (hL : 0≤L) (hLU : L≤U)
    (hγ : ∀ i∈P, 0≤γ i ∧ γ i≤U)
    (H : ℝ → ℝ) (hInt : IntervalIntegrable (fun t => 2*t*H t) volume L U)
    (hCard : (P.card:ℝ) ≤ C)
    (hCount : ∀ t∈Icc L U, H t ≤ phaseFiniteCountLT P γ t) :
    (∑ i∈P, (γ i)^2) ≤ C*U^2 - ∫ t in L..U, 2*t*H t := by
  have hU := hL.trans hLU
  let f (t : ℝ) := 2*t*phaseFiniteCountLT P γ t
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    phaseFiniteWeightedCount_integrable P γ a b
  have h₀ : 0≤ ∫ t in (0:ℝ)..L, f t := by
    apply intervalIntegral.integral_nonneg hL
    intro t ht
    have H₀ : 0≤phaseFiniteCountLT P γ t :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    exact mul_nonneg (mul_nonneg (by norm_num) ht.1) H₀
  have h₁ : (∫ t in L..U, 2*t*H t) ≤ ∫ t in L..U, f t := by
    apply intervalIntegral.integral_mono_on hLU hInt (hf L U)
    intro t ht
    exact mul_le_mul_of_nonneg_left (hCount t ht) (mul_nonneg (by norm_num) (hL.trans ht.1))
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (hf 0 L) (hf L U)
  have hLe : (∫ t in L..U, 2*t*H t) ≤ ∫ t in (0:ℝ)..U, f t := by linarith only [h₀,h₁,hAdd]
  rw [phaseFiniteCount_secondMoment P γ hU hγ]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hCard (sq_nonneg _)) hLe

#print axioms phaseFiniteMoment_le_of_count_bounds

end Nuttall
