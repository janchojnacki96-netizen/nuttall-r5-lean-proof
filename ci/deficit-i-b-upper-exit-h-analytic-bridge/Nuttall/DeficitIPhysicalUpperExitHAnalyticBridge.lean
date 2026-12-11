import Nuttall.DeficitIAiryExitShift
import Nuttall.DeficitIVerticalSeamMorera
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Analytic matrix operations for the strict sides of the upper seam.
The Boolean is fixed on each strict side; it is not differentiated. -/
namespace Nuttall.DeficitI
open Complex Filter Set
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

theorem upper_exit_shift_entry_analyticAt
    {P : ℂ → Mat} {c : ℂ → ℂ} {w : ℂ} (inside : Bool)
    (hP : ∀ i j, AnalyticAt ℂ (fun z => P z i j) w)
    (hc : AnalyticAt ℂ c w) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => d7ShiftExit inside (P z) (c z) i j) w := by
  cases inside
  · exact hP i j
  · have hJ (i j : Fin 2) : AnalyticAt ℂ (fun z => d7ExitShear (c z) i j) w := by
      fin_cases i <;> fin_cases j
      · exact analyticAt_const
      · exact hc
      · exact analyticAt_const
      · exact analyticAt_const
    change AnalyticAt ℂ (fun z => (P z*d7ExitShear (c z)) i j) w
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((hP i 0).mul (hJ 0 j)).add ((hP i 1).mul (hJ 1 j))

theorem upper_nonsingular_matrix_inverse_entry_analyticAt
    {P : ℂ → Mat} {w : ℂ}
    (hP : ∀ i j, AnalyticAt ℂ (fun z => P z i j) w)
    (hd : (P w).det ≠ 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => (P z)⁻¹ i j) w := by
  have hDet : AnalyticAt ℂ (fun z => (P z).det) w := by
    simp only [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hInvDet : AnalyticAt ℂ (fun z => ((P z).det)⁻¹) w := hDet.inv hd
  have hAdj : AnalyticAt ℂ (fun z => (P z).adjugate i j) w := by
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact hP 1 1
    · exact (hP 0 1).neg
    · exact (hP 1 0).neg
    · exact hP 0 0
  have he (z : ℂ) : ((P z)⁻¹) i j = ((P z).det)⁻¹ * (P z).adjugate i j := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv] <;> rfl
  simp_rw [he]
  exact hInvDet.mul hAdj

set_option maxHeartbeats 1000000 in
theorem upper_exit_H_entry_analyticAt_on_strict_side
    {S : ℂ → Matrix (Fin 1) (Fin 2) ℂ} {P : ℂ → Mat} {c : ℂ → ℂ} {w : ℂ}
    (inside : Bool)
    (hS : ∀ i j, AnalyticAt ℂ (fun z => S z i j) w)
    (hP : ∀ i j, AnalyticAt ℂ (fun z => P z i j) w)
    (hc : AnalyticAt ℂ c w) (hd : (P w).det ≠ 0) (i : Fin 1) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (S z*(d7ShiftExit inside (P z) (c z))⁻¹) i j) w := by
  have he : (d7ShiftExit inside (P w) (c w)).det ≠ 0 := by
    cases inside
    · exact hd
    · change (P w*d7ExitShear (c w)).det ≠ 0
      rw [Matrix.det_mul,d7ExitShear_det,mul_one]
      exact hd
  have hInv := upper_nonsingular_matrix_inverse_entry_analyticAt
    (upper_exit_shift_entry_analyticAt inside hP hc) he
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hS i 0).mul (hInv 0 j)).add ((hS i 1).mul (hInv 1 j))

/-- Apply Morera entrywise after an actual common completion has been
shown continuous on an open neighborhood. The two raw analytic
branches must agree with the completion on their own strict halves. -/
theorem upper_exit_H_entry_analyticOnNhd_of_completed_seam
    {a : ℝ} {U : Set ℂ} {H Hplus Hminus : ℂ → Matrix (Fin 1) (Fin 2) ℂ}
    (hU : IsOpen U)
    (hH : ∀ i j, ContinuousOn (fun z => H z i j) U)
    (hPlus : ∀ i j, AnalyticOnNhd ℂ (fun z => Hplus z i j) (U ∩ {z : ℂ | z.re<a}))
    (hMinus : ∀ i j, AnalyticOnNhd ℂ (fun z => Hminus z i j) (U ∩ {z : ℂ | a<z.re}))
    (hEqP : EqOn H Hplus (U ∩ {z : ℂ | z.re<a}))
    (hEqM : EqOn H Hminus (U ∩ {z : ℂ | a<z.re}))
    (i : Fin 1) (j : Fin 2) : AnalyticOnNhd ℂ (fun z => H z i j) U := by
  have hWp : DifferentiableOn ℂ (fun z => H z i j) (U ∩ {z : ℂ | z.re<a}) := by
    apply (hPlus i j).differentiableOn.congr
    exact fun z hz => congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ => M i j) (hEqP hz)
  have hEm : DifferentiableOn ℂ (fun z => H z i j) (U ∩ {z : ℂ | a<z.re}) := by
    apply (hMinus i j).differentiableOn.congr
    exact fun z hz => congrArg (fun M : Matrix (Fin 1) (Fin 2) ℂ => M i j) (hEqM hz)
  exact (differentiableOn_of_continuous_vertical_seam hU (hH i j) hWp hEm).analyticOnNhd hU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.upper_exit_shift_entry_analyticAt
#print axioms Nuttall.DeficitI.upper_nonsingular_matrix_inverse_entry_analyticAt
#print axioms Nuttall.DeficitI.upper_exit_H_entry_analyticAt_on_strict_side
#print axioms Nuttall.DeficitI.upper_exit_H_entry_analyticOnNhd_of_completed_seam
