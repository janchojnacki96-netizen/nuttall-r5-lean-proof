import Nuttall.FiniteScalarGeometry
import Nuttall.ShiftCriticalSplit
import Nuttall.ShiftedMomentWronskianAtKnots

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- With at most two active theta terms the full norm has a strict
margin. The estimate covers both initial cells without table entries. -/
theorem norm_summedCorrectedShiftCore_sub_lt_of_lastActiveTheta_le_two
    {M k : ℕ} (hk : 2*(k-1) ≤ M) {r u : ℝ} (hr : 256 ≤ r)
    (hrM : r ≤ (M:ℝ)+1) (hu : 0 < u) (hK : lastActiveTheta u ≤ 2) :
    ‖summedCorrectedShiftCore M k u-shiftSignMatrix k‖ < 1 := by
  have hr₀ : 0 < r := by linarith
  have hu₁ : u ≤ 1 := by
    apply le_cutoff_of_lastActiveTheta_lt (K := 3) (by omega)
    have h := Real.add_one_le_exp (2:ℝ)
    norm_num at h ⊢
    exact h
  have h := norm_summedCorrectedShiftCore_sub_le_split hk hr₀ hrM hu hu₁
  simp only [Finset.Ico_eq_empty_of_le hK, Finset.sum_empty, add_zero, one_mul] at h
  have hinv : 1/r ≤ (1/256:ℝ) := one_div_le_one_div_of_le (by norm_num) hr
  have hroot : Real.sqrt (Real.pi/r) ≤ (1/8:ℝ) := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, (div_le_iff₀ hr₀).2 ?_⟩
    nlinarith only [hr,Real.pi_lt_four]
  have hweight : 1/Real.sqrt 2 ≤ (3/4:ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ)))).2
    have hlow : (4/3:ℝ) ≤ Real.sqrt 2 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      norm_num
    linarith only [hlow]
  have hE : 1/r+Real.sqrt (Real.pi/r) ≤ (33/256:ℝ) := by
    linarith only [hinv,hroot]
  have hsum : 1+(1/r+Real.sqrt (Real.pi/r)) ≤ (1+33/256:ℝ) := by linarith only [hE]
  have hmul := mul_le_mul hsum hweight (by positivity) (by norm_num)
  linarith only [h,hE,hmul]

/-- Positivity away from the knots for the two initial cells at level
m=2r, using the analytic full-norm margin. -/
theorem shiftedMomentWronskian_pos_of_lastActiveTheta_le_two {r p k : ℕ} {u : ℝ}
    (hr : 256 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hK : lastActiveTheta u ≤ 2)
    (hoff : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian (2*r-p) k u := by
  have hdim := scalarRankBlock_dimensions (R := 256) (by decide) hr hk hkp hpr
  have hL : k ≤ 2*r-p := by omega
  apply shiftedMomentWronskian_pos_of_norm_margin hL hu hoff
  exact norm_summedCorrectedShiftCore_sub_lt_of_lastActiveTheta_le_two (r := 256) hdim.2.1
    (by norm_num) (by exact_mod_cast hdim.1) hu hK

/-- The same two cells also have positive Wronskians at theta knots
when all matrix entries involve positive moment indices. -/
theorem shiftedMomentWronskian_pos_at_knots_of_lastActiveTheta_le_two
    {r p k : ℕ} {u : ℝ} (hr : 256 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hL : k < 2*r-p) (hu : 0 < u) (hK : lastActiveTheta u ≤ 2) :
    0 < shiftedMomentWronskian (2*r-p) k u := by
  have hdim := scalarRankBlock_dimensions (R := 256) (by decide) hr hk hkp hpr
  apply shiftedMomentWronskian_pos_at_knots_of_norm_margin hL hdim.2.1 hu
  exact norm_summedCorrectedShiftCore_sub_lt_of_lastActiveTheta_le_two (r := 256) hdim.2.1
    (by norm_num) (by exact_mod_cast hdim.1) hu hK

#print axioms shiftedMomentWronskian_pos_at_knots_of_lastActiveTheta_le_two
#print axioms shiftedMomentWronskian_pos_of_lastActiveTheta_le_two

end Nuttall
