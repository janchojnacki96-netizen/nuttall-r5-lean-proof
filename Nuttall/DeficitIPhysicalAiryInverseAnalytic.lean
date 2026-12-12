import Nuttall.DeficitIAiryMatchingAdapter
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Principal-sector analyticity of the actual polar Airy inverse
factors. This rewrites the polar norm-argument formula to one branch of
cpow before taking derivatives: arg on its own is not holomorphic. -/
namespace Nuttall.DeficitI
open Complex Filter Set
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

theorem physical_Airy_polarPower_eq_cpow {z : ℂ} (hz : z ≠ 0) (α : ℝ) :
    d7PolarPower ‖z‖ z.arg α=z^(α:ℂ) := by
  have hPolar : (‖z‖:ℂ)*d7Phase z.arg=z := Complex.norm_mul_exp_arg_mul_I z
  have h := d7_polar_cpow ‖z‖ z.arg α (norm_pos_iff.mpr hz) (Complex.arg_mem_Ioc z)
  rw [hPolar] at h
  exact h.symm

theorem physical_Airy_polarPower_analyticAt_principal
    {w : ℂ} (hw : w ∈ slitPlane) (α : ℝ) :
    AnalyticAt ℂ (fun z => d7PolarPower ‖z‖ z.arg α) w := by
  have h : AnalyticAt ℂ (fun z : ℂ => z^(α:ℂ)) w :=
    analyticAt_id.cpow analyticAt_const hw
  apply h.congr
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with z hz
  exact (physical_Airy_polarPower_eq_cpow (Complex.slitPlane_ne_zero hz) α).symm

private theorem physical_Airy_analytic_diagonal_entry
    {w : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => Matrix.diagonal (![f z,g z]:Fin 2 → ℂ) i j) w := by
  fin_cases i <;> fin_cases j
  · exact hf
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hg

theorem physical_Airy_inverse_factors_analyticAt_principal
    {w : ℂ} (hw : w ∈ slitPlane) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => d7B0Inverse z z.arg i j) w ∧
    AnalyticAt ℂ (fun z => d7RightInverse z z.arg i j) w := by
  have hB (k : Fin 2) : AnalyticAt ℂ (fun z => d7LeftInverse z z.arg k j) w :=
    physical_Airy_analytic_diagonal_entry
      (physical_Airy_polarPower_analyticAt_principal hw (1/4))
      (physical_Airy_polarPower_analyticAt_principal hw (-(1/4))) k j
  have hT (b : Bool) : AnalyticAt ℂ (fun z => d7ColumnExp z z.arg b) w :=
    (analyticAt_const.mul
      (analyticAt_const.mul (physical_Airy_polarPower_analyticAt_principal hw (3/2)))).cexp
  constructor
  · simp only [d7B0Inverse,Matrix.mul_apply,Fin.sum_univ_two]
    exact (analyticAt_const.mul (hB 0)).add (analyticAt_const.mul (hB 1))
  · exact physical_Airy_analytic_diagonal_entry (hT true) (hT false) i j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_Airy_polarPower_eq_cpow
#print axioms Nuttall.DeficitI.physical_Airy_polarPower_analyticAt_principal
#print axioms Nuttall.DeficitI.physical_Airy_inverse_factors_analyticAt_principal
