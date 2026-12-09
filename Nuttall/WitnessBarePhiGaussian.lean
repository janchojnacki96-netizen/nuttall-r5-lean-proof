import Nuttall.WitnessTailScalarBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Nuttall

open MeasureTheory Set

noncomputable def witnessBareSummand (n : ℕ) (u : ℝ) : ℝ :=
  (2 * (n : ℝ)^4 * Real.pi^2 * Real.exp (9*u) -
    3 * (n : ℝ)^2 * Real.pi * Real.exp (5*u)) *
    Real.exp (-(n : ℝ)^2 * Real.pi * Real.exp (4*u))

noncomputable def witnessBarePhi (u : ℝ) : ℝ := ∑' n, witnessBareSummand n u

private theorem witnessBareSummand_zero (u : ℝ) : witnessBareSummand 0 u = 0 := by
  simp [witnessBareSummand]

private theorem phiSummand_le_doubleExp (n : ℕ) (u : ℝ) :
    witnessBareSummand n u ≤
      16*Real.exp (u - (n:ℝ)^2*Real.pi*Real.exp (4*u)/2) := by
  let x := (n:ℝ)^2*Real.pi*Real.exp (4*u)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have H := Real.pow_div_factorial_le_exp (x/2) (by positivity) 2
  have hP : 2*x^2-3*x ≤ 16*Real.exp (x/2) := by
    norm_num [Nat.factorial] at H
    nlinarith only [H,hx]
  have hE₉ : Real.exp (9*u) = Real.exp u*(Real.exp (4*u))^2 := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num
    ring
  have hE₅ : Real.exp (5*u) = Real.exp u*Real.exp (4*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : witnessBareSummand n u = Real.exp u*(2*x^2-3*x)*Real.exp (-x) := by
    unfold witnessBareSummand
    rw [hE₉,hE₅]
    dsimp [x]
    rw [show -(n:ℝ)^2 * Real.pi * Real.exp (4*u) =
      -((n:ℝ)^2*Real.pi*Real.exp (4*u)) by ring]
    ring
  change _ ≤ 16*Real.exp (u-x/2)
  rw [he]
  calc
    _ ≤ Real.exp u*(16*Real.exp (x/2))*Real.exp (-x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by
      rw [show u-x/2 = u+x/2+(-x) by ring,Real.exp_add,Real.exp_add]
      ring

/-- A summable geometric comparison gives a double-exponential upper
bound for the actual theta sum on the nonnegative half-line. -/
theorem witnessBarePhi_le_doubleExp {u : ℝ} (hu : 0 ≤ u)
    (hS : Summable (fun n : ℕ => witnessBareSummand n u)) :
    witnessBarePhi u ≤ 32*Real.exp (u-Real.pi*Real.exp (4*u)/2) := by
  let A := Real.pi*Real.exp (4*u)/2
  let q := Real.exp (-A)
  have hA : (3/2:ℝ) ≤ A := by
    have H := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ 4*u))
      Real.pi_pos.le
    dsimp [A]
    nlinarith only [H,Real.pi_gt_three]
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1/2 := by
    have HD : (2:ℝ) ≤ Real.exp A := by
      have := Real.add_one_le_exp A
      linarith only [this,hA]
    dsimp [q]
    rw [Real.exp_neg]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2) HD
  have hq1 : q < 1 := hq'.trans_lt (by norm_num)
  let K := 16*Real.exp (u-A)
  have hs : Summable (fun n : ℕ => witnessBareSummand (n+1) u) :=
    (summable_nat_add_iff 1).2 hS
  have hG := (summable_geometric_of_lt_one hq hq1).mul_left K
  have H (n : ℕ) : witnessBareSummand (n+1) u ≤ K*q^n := by
    refine (phiSummand_le_doubleExp _ _).trans ?_
    have hnn : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hneg : 0 ≤ A := by linarith only [hA]
    have hbound := mul_le_mul_of_nonneg_left hnn hneg
    dsimp [K,q]
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ 16*Real.exp (u-A+(n:ℝ)*(-A)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        push_cast
        change u - ((n:ℝ)+1)^2*Real.pi*Real.exp (4*u)/2 ≤ u-A+(n:ℝ)*(-A)
        dsimp [A] at hbound ⊢
        nlinarith only [hbound]
      _ = _ := by rw [Real.exp_add]; ring
  rw [witnessBarePhi,← hS.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one,witnessBareSummand_zero,zero_add]
  calc
    _ ≤ ∑' n : ℕ,K*q^n := hs.tsum_le_tsum H hG
    _ = K*(1-q)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
    _ ≤ K*2 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/2)
        (show (1/2:ℝ) ≤ 1-q by linarith only [hq'])
      norm_num at this
      exact this
    _ = _ := by dsimp [K,A]; ring

/-- Uniform integrable tail envelope for the actual nonnegative-index
moment integrands used in the two point witnesses. -/
theorem witnessBarePhi_moment_tail_le {t L u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hL : 0 ≤ L) (hL' : L ≤ 256) (hu : 3 ≤ u) (s : ℕ)
    (hS : Summable (fun n : ℕ => witnessBareSummand n (t+u))) :
    witnessBarePhi (t+u)*((L*u)^s/(s.factorial:ℝ)) ≤
      (32*Real.exp (-60000))*Real.exp (-u) := by
  have hu' : 0 ≤ u := by linarith only [hu]
  have htu : 0 ≤ t+u := add_nonneg ht hu'
  have H := Real.pow_div_factorial_le_exp (L*u) (mul_nonneg hL hu') s
  have HP := witnessBarePhi_le_doubleExp htu hS
  calc
    _ ≤ (32*Real.exp (t+u-Real.pi*Real.exp (4*(t+u))/2))*Real.exp (L*u) :=
      mul_le_mul HP H (by positivity) (by positivity)
    _ = 32*Real.exp (t+u+L*u-Real.pi*Real.exp (4*(t+u))/2) := by
      rw [mul_assoc, ←Real.exp_add]
      congr 2
      ring
    _ ≤ 32*Real.exp (-60000-u) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (witness_moment_tail_exponent ht ht' hL' hu)) (by norm_num)
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add,mul_assoc]

#print axioms witnessBarePhi_le_doubleExp
#print axioms witnessBarePhi_moment_tail_le

end Nuttall
