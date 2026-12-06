import Nuttall.PointWitnessSharpRealTail
import W5.PhiPositivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators

private theorem rank500_cutoff_coordinate :
    (6251:ℝ) ≤ Real.pi*Real.exp (4*(20742*(12/131072):ℝ)) := by
  let c : ℝ := 4*(20742*(12/131072))
  have hc : 0≤c := by norm_num [c]
  have H := Real.sum_le_exp_of_nonneg hc 20
  calc
    _ ≤ (3.14159:ℝ)*(∑ j ∈ Finset.range 20, c^j/(j.factorial:ℝ)) := by
      norm_num [c,Finset.sum_range_succ]
    _ ≤ (3.14159:ℝ)*Real.exp c := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by norm_num : (3.14159:ℝ)≤3.14159265358979323846).trans Real.pi_gt_d20.le)
      (Real.exp_nonneg _)

private theorem rank500_cutoff_prefactor :
    (12/131072:ℝ)*(4*(6251:ℝ)^3) ≤ Real.exp 19 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤19) 24)
  norm_num [Finset.sum_range_succ]

/-- At the first zero entry of the proposed rank-500 mass archive,
an analytic bound already fits the actual grid-check allowance. The
lemma itself requires no archive entries or machine computations. -/
theorem rank500_mass_small_from_exact_cutoff {j : ℕ} (hj : 20742≤j) :
    |(12/131072:ℝ)*W5.Phi ((j:ℝ)*(12/131072))| ≤ 1024/(2:ℝ)^9000 := by
  let u := (j:ℝ)*(12/131072)
  have hu : 0≤u := by dsimp [u]; positivity
  have H : (20742:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hu' : (20742:ℝ)*(12/131072) ≤ u :=
    mul_le_mul_of_nonneg_right H (by norm_num)
  have hx : (6251:ℝ)≤Real.pi*Real.exp (4*u) :=
    rank500_cutoff_coordinate.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hu'])) Real.pi_pos.le)
  have he : Real.exp (-6232) ≤ (2:ℝ)^(-8990:ℤ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    apply Real.exp_le_exp.mpr
    linarith only [Real.log_two_lt_d9]
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (W5.Phi_pos u hu).le)]
  calc
    _ ≤ (12/131072:ℝ)*(4*(6251:ℝ)^3*Real.exp (-6251)) :=
      mul_le_mul_of_nonneg_left
        (witness_phi_le_cubic_exp_of_coordinate_ge hu (by norm_num) hx) (by norm_num)
    _ ≤ Real.exp 19*Real.exp (-6251) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right rank500_cutoff_prefactor (Real.exp_nonneg _)
    _ = Real.exp (-6232) := by rw [← Real.exp_add]; norm_num
    _ ≤ (2:ℝ)^(-8990:ℤ) := he
    _ = 1024/(2:ℝ)^9000 := by
      rw [show (-8990:ℤ)=10-9000 by decide,zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
      rw [show (2:ℝ)^(10:ℤ)=1024 by norm_num]
      exact congrArg (fun z : ℝ => 1024/z) (zpow_natCast (2:ℝ) 9000)

theorem rank500_mass_zero_suffix_exact_cutoff (mass : ℕ → ℤ)
    (hprefix : ∀ j<20742,
      |(mass j:ℝ)/(2:ℝ)^9000-(12/131072:ℝ)*W5.Phi ((j:ℝ)*(12/131072))| ≤
        1024/(2:ℝ)^9000)
    (hzero : ∀ j, 20742≤j → j<65556 → mass j=0) :
    ∀ j<65556,
      |(mass j:ℝ)/(2:ℝ)^9000-(12/131072:ℝ)*W5.Phi ((j:ℝ)*(12/131072))| ≤
        1024/(2:ℝ)^9000 := by
  intro j hj
  by_cases h : j<20742
  · exact hprefix j h
  · have H := le_of_not_gt h
    rw [hzero j H hj, Int.cast_zero, zero_div, zero_sub, abs_neg]
    exact rank500_mass_small_from_exact_cutoff H

#print axioms rank500_mass_small_from_exact_cutoff
#print axioms rank500_mass_zero_suffix_exact_cutoff

end Nuttall
