import Nuttall.ShiftEarlierSum
import Nuttall.ShiftEarlierQuantitativeStart
import Nuttall.ShiftCriticalCorrectionQuantitative
import Nuttall.ShiftedMomentWronskianAtKnots

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

private theorem lastActiveTheta_large_of_four_lt {u : ℝ} (hu : 4 < u) :
    2800 ≤ lastActiveTheta u := by
  have h₈ : (2800:ℝ) < Real.exp 8 := by
    rw [show Real.exp 8 = (Real.exp 1)^8 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 8]
    exact (show (2800:ℝ) < (27/10:ℝ)^8 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 8)
  have h : (2800:ℕ) < ⌈Real.exp (2*u)⌉₊ := Nat.lt_ceil.2 (by
    exact_mod_cast h₈.trans_le (Real.exp_le_exp.2 (by linarith : 8 ≤ 2*u)))
  unfold lastActiveTheta
  omega

/-- Positive central matrix margin for all r ≥ 10¹¹, with the strict
last-active-index convention also at the knots. -/
theorem norm_summedCorrectedShiftCore_sub_lt_of_large_rank {M k : ℕ} {r u : ℝ}
    (hr : 10^11 ≤ r) (hrM : r-1 ≤ (M:ℝ)) (hkr : (k:ℝ) ≤ 2*r)
    (hk : 2*(k-1) ≤ M) (hu : 0 < u) (huB : u ≤ shiftCriticalCutoff r) :
    ‖summedCorrectedShiftCore M k u-shiftSignMatrix k‖ < 1 := by
  let B := shiftCriticalCutoff r
  let E := B*(1/r+Real.sqrt (Real.pi/r))
  let K := lastActiveTheta u
  let S := ∑ n ∈ Finset.Ico 2 K,
    (Real.sqrt (n:ℝ))⁻¹ * ‖shiftCore M k (thetaKnot n/u)‖
  have hr' : 1 < r := by linarith
  have hE : 0 ≤ E := by
    have hB : 0 ≤ B := hu.le.trans huB
    dsimp [E]
    positivity
  have hEmax : E ≤ 44/1000000 := (shiftCriticalCorrection_large_rank_lt hr).le
  have hM := norm_summedCorrectedShiftCore_sub_le_last hk (by linarith : 0 < r)
    (by linarith : r ≤ (M:ℝ)+1) hu huB
  change _ ≤ E+(1+E)*(if 2 ≤ K then 1/Real.sqrt (K:ℝ)+S else 0) at hM
  apply hM.trans_lt
  have finish {z : ℝ} (hz₀ : 0 ≤ z) (hz : z ≤ 995/1000) :
      E+(1+E)*z < 1 := by
    have h := mul_le_mul (add_le_add le_rfl hEmax) hz hz₀ (by norm_num : (0:ℝ) ≤ 1+44/1000000)
    linarith only [h,hEmax]
  by_cases hK : 2 ≤ K
  · rw [if_pos hK]
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
    apply finish (add_nonneg (by positivity) hS)
    by_cases hsmall : u ≤ 4
    · have hs := norm_earlier_shift_sum_le_quantitative hr' hrM hkr hk hu hsmall
      have ⟨hP,hQ,hD⟩ := shiftEarlier_four_bounds hr
      have hlast : 1/Real.sqrt (K:ℝ) ≤ 71/100 := by
        have hsK : (100/71:ℝ) ≤ Real.sqrt (K:ℝ) := by
          apply (Real.le_sqrt (by norm_num) (by positivity)).2
          exact (by norm_num : (100/71:ℝ)^2 ≤ 2).trans (by exact_mod_cast hK)
        apply (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < K by omega)))).2
        linarith
      change S ≤ _ at hs
      linarith only [hs,hP,hQ,hD,hlast]
    · have hs := norm_earlier_shift_sum_le_quantitative hr' hrM hkr hk hu huB
      have ⟨hP,hQ,hD⟩ := shiftEarlier_cutoff_bounds hr
      have hKbig : 2800 ≤ K := lastActiveTheta_large_of_four_lt (lt_of_not_ge hsmall)
      have hlast : 1/Real.sqrt (K:ℝ) ≤ 19/1000 := by
        have hsK : (1000/19:ℝ) ≤ Real.sqrt (K:ℝ) := by
          apply (Real.le_sqrt (by norm_num) (by positivity)).2
          exact (by norm_num : (1000/19:ℝ)^2 ≤ 2800).trans (by exact_mod_cast hKbig)
        apply (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < K by omega)))).2
        linarith
      change S ≤ _ at hs
      linarith only [hs,hP,hQ,hD,hlast]
  · rw [if_neg hK]
    exact finish le_rfl (by norm_num)

private theorem norm_large_rank_wronskian_matrix {r p k : ℕ} (hr : 10^11 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) {u : ℝ} (hu : 0 < u)
    (huB : u ≤ shiftCriticalCutoff r) :
    ‖summedCorrectedShiftCore (2*r-p+k-2) k u-shiftSignMatrix k‖ < 1 := by
  let M := 2*r-p+k-2
  have hMr : r-1 ≤ M := by dsimp [M]; omega
  have hdim : 2*(k-1) ≤ M := by dsimp [M]; omega
  have hrM : (r:ℝ)-1 ≤ M := by
    have h : r ≤ M+1 := by omega
    have hrM' : (r:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast h
    linarith
  have hkr : (k:ℝ) ≤ 2*(r:ℝ) := by
    exact_mod_cast (show k ≤ 2*r by omega)
  exact norm_summedCorrectedShiftCore_sub_lt_of_large_rank (by exact_mod_cast hr) hrM hkr hdim hu huB

/-- Positive shifted Wronskians on the central interval, off the knots. -/
theorem shiftedMomentWronskian_pos_of_large_rank {r p k : ℕ} (hr : 10^11 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) {u : ℝ} (hu : 0 < u)
    (huB : u ≤ shiftCriticalCutoff r)
    (hkn : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian (2*r-p) k u :=
  shiftedMomentWronskian_pos_of_norm_margin (by omega) hu hkn
    (norm_large_rank_wronskian_matrix hr hk hkp hpr hu huB)

/-- Positive proper shifted Wronskians also at the knots. -/
theorem shiftedMomentWronskian_pos_at_knots_of_large_rank {r p k : ℕ} (hr : 10^11 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hL : k < 2*r-p)
    {u : ℝ} (hu : 0 < u) (huB : u ≤ shiftCriticalCutoff r) :
    0 < shiftedMomentWronskian (2*r-p) k u :=
  shiftedMomentWronskian_pos_at_knots_of_norm_margin hL (by omega) hu
    (norm_large_rank_wronskian_matrix hr hk hkp hpr hu huB)

#print axioms norm_summedCorrectedShiftCore_sub_lt_of_large_rank
#print axioms shiftedMomentWronskian_pos_of_large_rank
#print axioms shiftedMomentWronskian_pos_at_knots_of_large_rank

end Nuttall
