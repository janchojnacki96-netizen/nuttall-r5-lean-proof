import Nuttall.PointWitnessComplexSeries
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

/-- Summing the Gaussian bounds over n≥1 preserves a double exponential
on the nonnegative real part of the closed strip. -/
theorem norm_phiWitnessComplex_le_right {z : ℂ}
    (hre : 0 ≤ z.re) (him : |z.im| ≤ 1/4) :
    ‖phiWitnessComplex z‖ ≤ 228*Real.exp (z.re-Real.pi*Real.exp (4*z.re)/4) := by
  let A := Real.pi*Real.exp (4*z.re)/4
  let q := Real.exp (-A)
  let C := 76*Real.exp (z.re-A)
  have hA : (3/4:ℝ) ≤ A := by
    have H := mul_le_mul Real.pi_gt_three.le
      (Real.one_le_exp (by positivity : 0 ≤ 4*z.re)) (by norm_num : (0:ℝ) ≤ 1) Real.pi_pos.le
    dsimp [A]
    linarith only [H]
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 2/3 := by
    have hE := Real.add_one_le_exp A
    have H : (3/2:ℝ) ≤ Real.exp A := by linarith only [hE,hA]
    dsimp [q]
    rw [Real.exp_neg]
    calc
      _ ≤ ((3/2:ℝ))⁻¹ := inv_anti₀ (by norm_num) H
      _ = _ := by norm_num
  have hq1 : q < 1 := hq'.trans_lt (by norm_num)
  have hS : HasSum (fun n : ℕ => C*q^n) (C*(1-q)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hq hq1]
    exact (summable_geometric_of_lt_one hq hq1).hasSum.mul_left C
  have hb (n : ℕ) : ‖phiComplexSummand (n+1) z‖ ≤ C*q^n := by
    have H := pointWitness_complexSummand_norm_le_strip (n+1) him
    have hn : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hnA := mul_le_mul_of_nonneg_right hn (show 0 ≤ A by linarith only [hA])
    refine H.trans ?_
    have hQ : C*q^n = 76*Real.exp (z.re-A+(n:ℝ)*(-A)) := by
      dsimp [C,q]
      rw [← Real.exp_nat_mul, Real.exp_add]
      ring
    rw [hQ]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    push_cast
    dsimp [A] at hnA ⊢
    linarith only [hnA]
  have hphi := (summable_norm_phiComplexSummand him).of_norm
  have hz : phiComplexSummand 0 z = 0 := by
    simp [phiComplexSummand,phiComplexCoordinate]
  rw [phiWitnessComplex,← hphi.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,hz,zero_add]
  calc
    _ ≤ C*(1-q)⁻¹ := tsum_of_norm_bounded hS hb
    _ ≤ C*3 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [C]; positivity)
      have H := inv_anti₀ (by norm_num : (0:ℝ) < 1/3)
        (show (1/3:ℝ) ≤ 1-q by linarith only [hq'])
      norm_num at H
      exact H
    _ = _ := by dsimp [C,A]; ring

#print axioms norm_phiWitnessComplex_le_right

end Nuttall
