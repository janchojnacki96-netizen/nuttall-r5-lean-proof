import Nuttall.DeficitIPhysicalTipHActual

/-! Fixed-radius bounds for the actual bounded matrix factors in the
physical Airy inverse. No asymptotic large-ζ formula is used at the tip. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Matrix.Norms.Operator
noncomputable section

theorem physicalTipHalfWeight_both_norm_le {d L : ℝ} {w : ℂ}
    (hL : ‖weightLog d w‖ ≤ L) :
    ‖(physicalTipHalfWeightUnit d w : Mat)‖ ≤ Real.exp (L/2) ∧
    ‖(↑(physicalTipHalfWeightUnit d w)⁻¹ : Mat)‖ ≤ Real.exp (L/2) := by
  let x := weightLog d w / 2
  let t := Complex.exp x
  have hx : ‖x‖ ≤ L/2 := by
    have hh : ‖x‖ = ‖weightLog d w‖/2 := by
      dsimp only [x]
      rw [norm_div]
      norm_num
    rw [hh]
    linarith
  have h₁ : ‖t‖ ≤ Real.exp (L/2) := by
    change ‖Complex.exp x‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hx)
  have h₂ : ‖t⁻¹‖ ≤ Real.exp (L/2) := by
    change ‖(Complex.exp x)⁻¹‖ ≤ _
    rw [← Complex.exp_neg,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hx))
  change ‖gaugeInv t‖ ≤ _ ∧ ‖gauge t‖ ≤ _
  constructor
  · rw [mat2_norm_eq_max_row_sum]
    simpa only [gaugeInv,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,norm_zero,
      add_zero,zero_add] using (max_le h₁ h₂)
  · rw [mat2_norm_eq_max_row_sum]
    simpa only [gauge,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,norm_zero,
      add_zero,zero_add] using (max_le h₂ h₁)

theorem physicalTip_d7Right_bound_closedChart {z : ℂ} {θ M : ℝ} (hM : ‖z‖ ≤ M) :
    ‖d7Right z θ‖ ≤ Real.exp ((2/3:ℝ)*M^(3/2:ℝ)) := by
  have hPow := Real.rpow_le_rpow (norm_nonneg z) hM (by norm_num : 0 ≤ (3/2:ℝ))
  have hcol (j : Bool) : ‖d7ColumnExp z θ j‖ ≤ Real.exp ((2/3:ℝ)*M^(3/2:ℝ)) := by
    let k : ℂ := -(2/3:ℂ)*((if j then (-1:ℂ) else 1)*d7PolarPower ‖z‖ θ (3/2))
    change ‖Complex.exp k‖ ≤ _
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm k).trans ?_
    have hh : ‖k‖ = (2/3:ℝ)*‖z‖^(3/2:ℝ) := by
      dsimp only [k]
      rw [Complex.norm_mul,Complex.norm_mul,d7PolarPower_norm _ _ _ (norm_nonneg z)]
      cases j <;> norm_num [norm_div]
    rw [hh]
    exact mul_le_mul_of_nonneg_left hPow (by norm_num)
  let v : Fin 2 → ℂ := ![d7ColumnExp z θ false,d7ColumnExp z θ true]
  have hv : ‖d7Right z θ‖ = ‖v‖ := Matrix.linfty_opNorm_diagonal v
  rw [hv]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2
  intro i
  fin_cases i
  · exact hcol false
  · exact hcol true

theorem physicalTip_exit_inverse_norm_le {d U Φ : ℝ} (q : ℕ)
    (inside : Bool) {w φ : ℂ} (hLog : ‖weightLog d w‖ ≤ U) (hφ : ‖φ‖ ≤ Φ) :
    ‖if inside then d7ExitShear
      (-d7ExitCoefficient (Complex.exp (weightLog d w)) φ (q:ℝ)) else (1:Mat)‖ ≤
      1 + Real.exp U * Real.exp ((q:ℝ)*Φ) := by
  let f := Complex.exp (weightLog d w)
  let v := d7ExitCoefficient f φ (q:ℝ)
  have hf : ‖f‖ ≤ Real.exp U := by
    change ‖Complex.exp (weightLog d w)‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hLog)
  have hφExp : ‖Complex.exp ((q:ℂ)*φ)‖ ≤ Real.exp ((q:ℝ)*Φ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hφ (by positivity)
  have hv : ‖v‖ ≤ Real.exp U*Real.exp ((q:ℝ)*Φ) := by
    change ‖f*Complex.exp ((q:ℂ)*φ)‖ ≤ _
    rw [Complex.norm_mul]
    exact mul_le_mul hf hφExp (norm_nonneg _) (Real.exp_pos _).le
  cases inside
  · change ‖(1:Mat)‖ ≤ _
    rw [norm_one]
    exact le_add_of_nonneg_right (by positivity)
  · change ‖d7ExitShear (-v)‖ ≤ _
    have ht := norm_add_le (1:Mat) (d7ExitShear (-v)-1)
    rw [add_comm (1:Mat),sub_add_cancel,norm_one,d7ExitShear_sub_one_norm,norm_neg] at ht
    exact ht.trans (add_le_add_left hv 1)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTipHalfWeight_both_norm_le
#print axioms Nuttall.DeficitI.physicalTip_d7Right_bound_closedChart
#print axioms Nuttall.DeficitI.physicalTip_exit_inverse_norm_le
