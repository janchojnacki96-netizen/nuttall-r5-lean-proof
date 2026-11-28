import Nuttall.ShiftCriticalCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Nuttall

/-- The cutoff and its logarithmic derivative have the explicit bounds
used in the large-rank monotonicity argument in §4.2. -/
theorem shiftCriticalCutoff_large_rank_bounds {r : ℝ} (hr : 10^11 ≤ r) :
    7 < shiftCriticalCutoff r ∧
      HasDerivAt shiftCriticalCutoff ((1+1/Real.log (384*r))/(4*r)) r ∧
      r*deriv shiftCriticalCutoff r < 13/50 := by
  have hr₀ : 0 < r := (by norm_num : 0 < (10:ℝ)^11).trans_le hr
  have hp : 0 < 384*r := by positivity
  have hL : 25 < Real.log (384*r) := by
    apply (Real.lt_log_iff_exp_lt hp).mpr
    calc
      Real.exp 25 = (Real.exp 1)^25 := by
        simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 25
      _ < (3:ℝ)^25 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg _) (by norm_num)
      _ ≤ 384*r := by norm_num at hr ⊢; linarith
  have hL₀ : 0 < Real.log (384*r) := by linarith
  have hbase : 0 < 8*r*Real.log (384*r) := by positivity
  have hcut : 7 < shiftCriticalCutoff r := by
    have hlog : 28 < Real.log (8*r*Real.log (384*r)) := by
      apply (Real.lt_log_iff_exp_lt hbase).mpr
      have he : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
      calc
        Real.exp 28 = (Real.exp 1)^28 := by
          simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 28
        _ < (11/4:ℝ)^28 := pow_lt_pow_left₀ he (Real.exp_nonneg _) (by norm_num)
        _ < 8*r*Real.log (384*r) := by
          have hh := mul_lt_mul_of_pos_left hL (show 0 < 8*r by positivity)
          norm_num at hr ⊢
          linarith only [hh,hr]
    unfold shiftCriticalCutoff
    linarith
  have h₁ : HasDerivAt (fun x : ℝ => 384*x) 384 r := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul (384:ℝ)
  have h₂ : HasDerivAt (fun x : ℝ => 8*x) 8 r := by
    simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul (8:ℝ)
  have hD : HasDerivAt shiftCriticalCutoff ((1+1/Real.log (384*r))/(4*r)) r := by
    have h := ((h₂.mul (h₁.log hp.ne')).log hbase.ne').div_const 4
    change HasDerivAt shiftCriticalCutoff
      ((8*Real.log (384*r)+8*r*(384/(384*r)))/(8*r*Real.log (384*r))/4) r at h
    convert h using 1
    field_simp [hr₀.ne', hL₀.ne']
  refine ⟨hcut,hD,?_⟩
  have hrec : 1/Real.log (384*r) < 1/25 :=
    one_div_lt_one_div_of_lt (by norm_num) hL
  rw [hD.deriv]
  calc
    r*((1+1/Real.log (384*r))/(4*r)) = (1+1/Real.log (384*r))/4 := by
      field_simp
    _ < 13/50 := by linarith only [hrec]

/-- A rational upper bound for the cutoff at the starting rank. -/
theorem shiftCriticalCutoff_large_rank_start_le :
    shiftCriticalCutoff (10^11) < 193/25 := by
  have he : (2718/1000:ℝ) < Real.exp 1 := (show (2718/1000:ℝ) < 2.7182818283 by norm_num).trans Real.exp_one_gt_d9
  have h31 : (2718/1000:ℝ)^31 < Real.exp 31 := by
    rw [show Real.exp 31 = (Real.exp 1)^31 by
      simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 31]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hhalf : (3/2:ℝ) ≤ Real.exp (1/2) := by
    convert Real.add_one_le_exp (1/2:ℝ) using 1 <;> norm_num
  have hlog : Real.log (384*(10:ℝ)^11) < 63/2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    calc
      384*(10:ℝ)^11 < (2718/1000:ℝ)^31*(3/2) := by norm_num
      _ ≤ Real.exp 31*Real.exp (1/2) :=
        mul_le_mul h31.le hhalf (by norm_num) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hnum : (25200000000000:ℝ) < Real.exp (772/25) := by
    have he' : Real.exp (3/25) ≤ 25/22 := by
      have h := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ (3/25:ℝ) by norm_num)
        (show (3/25:ℝ) < 1 by norm_num)
      convert h using 1 <;> norm_num
    have hneg : 22/25 ≤ Real.exp (-(3/25:ℝ)) := by
      rw [Real.exp_neg]
      have h := (inv_le_inv₀ (by norm_num : 0 < (25/22:ℝ)) (Real.exp_pos _)).mpr he'
      convert h using 1 <;> norm_num
    calc
      _ < (2718/1000:ℝ)^31*(22/25) := by norm_num
      _ ≤ Real.exp 31*Real.exp (-(3/25:ℝ)) :=
        mul_le_mul h31.le hneg (by norm_num) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hb : 0 < 8*(10:ℝ)^11*Real.log (384*(10:ℝ)^11) := by
    have h : 0 < Real.log (384*(10:ℝ)^11) := Real.log_pos (by norm_num)
    positivity
  have hcut : Real.log (8*(10:ℝ)^11*Real.log (384*(10:ℝ)^11)) < 772/25 := by
    apply (Real.log_lt_iff_lt_exp hb).mpr
    exact (show 8*(10:ℝ)^11*Real.log (384*(10:ℝ)^11) ≤ 25200000000000 by
      have h := mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ 8*(10:ℝ)^11 by norm_num)
      norm_num at h ⊢
      exact h).trans_lt hnum
  unfold shiftCriticalCutoff
  linarith only [hcut]

#print axioms shiftCriticalCutoff_large_rank_bounds
#print axioms shiftCriticalCutoff_large_rank_start_le

end Nuttall
