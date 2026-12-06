import Nuttall.MomentXiThetaDifferential
import Nuttall.ThetaAuxiliaryIntegral
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open scoped BigOperators

private noncomputable def xiPositiveThetaTerm (t : ℝ) (n : ℕ) :=
  Real.exp t * Real.exp (-(Real.pi*((n:ℝ)+1)^2*Real.exp (4*t)))

private theorem xiPositiveThetaTerm_summable (t : ℝ) :
    Summable (xiPositiveThetaTerm t) := by
  let X := Real.pi*Real.exp (4*t)
  have H := W5.theta_gaussian_polynomial_summable 0 X (by dsimp [X]; positivity)
  have H' := ((summable_nat_add_iff (f := fun n : ℕ =>
    (n:ℝ)^0*Real.exp (-X*(n:ℝ)^2)) 1).2 H).mul_left (Real.exp t)
  convert H' using 1
  funext n
  simp only [xiPositiveThetaTerm,pow_zero,one_mul,Nat.cast_succ,X]
  congr 2 <;> ring

private theorem xiTheta_eq_tsum_positive (t : ℝ) :
    momentXiTheta t = ∑' n : ℕ, xiPositiveThetaTerm t n := by
  rw [momentXiTheta,weightedTheta_eq_tsum]
  simp only [xiPositiveThetaTerm,tsum_mul_left]
  ring

theorem momentXiTheta_nonneg (t : ℝ) : 0 ≤ momentXiTheta t := by
  rw [xiTheta_eq_tsum_positive]
  exact tsum_nonneg fun n => by unfold xiPositiveThetaTerm; positivity

/-- Compare the unweighted theta tail to the auxiliary weighted tail,
using only the positive real half-line. -/
theorem momentXiTheta_le_auxiliary_div_pi (t : ℝ) (ht : 0 ≤ t) :
    momentXiTheta t ≤ auxiliaryTheta t/Real.pi := by
  have ha := auxiliarySummand_summable t
  have ha' := (summable_nat_add_iff (f:=fun n => auxiliarySummand n t) 1).2 ha
  have H (j : ℕ) : Real.pi*xiPositiveThetaTerm t j ≤ auxiliarySummand (j+1) t := by
    have H₁ : 1≤((j:ℝ)+1)^2 := by nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
    have H₂ : 1≤Real.exp (4*t) := Real.one_le_exp_iff.mpr (by positivity)
    have H₃ : 1≤((j:ℝ)+1)^2*Real.exp (4*t) := by
      simpa only [one_mul] using mul_le_mul H₁ H₂ (by positivity) (by positivity)
    have H₄ := mul_le_mul_of_nonneg_right H₃ (by
      unfold xiPositiveThetaTerm; positivity : 0 ≤ Real.pi*xiPositiveThetaTerm t j)
    unfold xiPositiveThetaTerm at H₄
    rw [one_mul] at H₄
    unfold auxiliarySummand xiPositiveThetaTerm
    push_cast
    rw [show (5:ℝ)*t=t+4*t by ring,Real.exp_add]
    rw [show -(↑j+1:ℝ)^2*Real.pi*Real.exp (4*t) =
      -(Real.pi*((j:ℝ)+1)^2*Real.exp (4*t)) by ring]
    convert H₄ using 1 <;> ring
  have HC := ((xiPositiveThetaTerm_summable t).mul_left Real.pi).tsum_le_tsum H ha'
  rw [tsum_mul_left,← xiTheta_eq_tsum_positive] at HC
  have hs : auxiliaryTheta t = ∑' j : ℕ, auxiliarySummand (j+1) t := by
    unfold auxiliaryTheta
    rw [ha.tsum_eq_zero_add]
    simp [auxiliarySummand]
  rw [← hs] at HC
  exact (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using HC)

/-- Decay of the auxiliary theta series supplies the two boundary
estimates for the real xi identity in a neighborhood of its center. -/
theorem momentXiTheta_value_deriv_le_decay (t : ℝ) (ht : 0≤t) :
    |momentXiTheta t| ≤ (5*auxiliaryTheta 0)*Real.exp (-t) ∧
    |deriv momentXiTheta t| ≤ (5*auxiliaryTheta 0)*Real.exp (-t) := by
  have hJ0 := momentXiTheta_nonneg t
  have hA0 := auxiliaryTheta_nonneg t
  have hJ : momentXiTheta t ≤ auxiliaryTheta t :=
    (momentXiTheta_le_auxiliary_div_pi t ht).trans (div_le_self hA0 (by linarith [Real.pi_gt_three]))
  have hA := auxiliaryTheta_le_exp_decay t ht
  have H : 5*auxiliaryTheta t ≤ (5*auxiliaryTheta 0)*Real.exp (-t) := by
    linarith only [hA,show (5*auxiliaryTheta 0)*Real.exp (-t) =
      5*(auxiliaryTheta 0*Real.exp (-t)) by ring]
  constructor
  · rw [abs_of_nonneg hJ0]
    exact (show momentXiTheta t≤5*auxiliaryTheta t by linarith only [hJ,hA0]).trans H
  · rw [momentXiTheta_deriv]
    exact (show |momentXiTheta t-4*auxiliaryTheta t|≤5*auxiliaryTheta t by
      exact abs_le.mpr ⟨by linarith only [hJ0,hA0],by linarith only [hJ,hA0]⟩).trans H

#print axioms momentXiTheta_value_deriv_le_decay

end Nuttall
