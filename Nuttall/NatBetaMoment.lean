import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Nuttall

open MeasureTheory intervalIntegral

/-- Polynomial beta integrals, by elementary integration by parts. -/
theorem integral_unit_natBeta (a b : ℕ) :
    (∫ x in (0:ℝ)..1,x^a*(1-x)^b) =
      (a.factorial:ℝ)*b.factorial/((a+b+1).factorial:ℝ) := by
  induction b generalizing a with
  | zero =>
    simp [integral_pow,Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hp : (a.factorial:ℝ) ≠ 0 := by positivity
    have ha : (a:ℝ)+1 ≠ 0 := by positivity
    field_simp [hp,ha]
  | succ b ih =>
    let G (x : ℝ) := x^(a+1)*(1-x)^(b+1)
    let L (x : ℝ) := x^a*(1-x)^(b+1)
    let R (x : ℝ) := x^(a+1)*(1-x)^b
    let d (x : ℝ) := ((a:ℝ)+1)*L x-((b:ℝ)+1)*R x
    have hg (x) : HasDerivAt G (d x) x := by
      have h := ((hasDerivAt_id x).pow (a+1)).mul
        (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (b+1))
      convert h using 1
      · rfl
      · dsimp [d,L,R]
        push_cast
        simp only [Nat.add_sub_cancel,zero_sub]
        ring
    have hd : Continuous d := by
      unfold d L R
      fun_prop
    have H := integral_deriv_eq_sub' (a:=0) (b:=1) G
      (funext fun x => (hg x).deriv)
      (fun x _ => (hg x).differentiableAt) hd.continuousOn
    have hG1 : G 1 = 0 := by simp [G]
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG1,hG0,sub_self] at H
    change (∫ x in (0:ℝ)..1,((a:ℝ)+1)*L x-((b:ℝ)+1)*R x) = 0 at H
    have hL : Continuous L := by unfold L; fun_prop
    have hR : Continuous R := by unfold R; fun_prop
    have hLint : IntervalIntegrable (fun x => ((a:ℝ)+1)*L x) volume 0 1 := by
      exact ((continuous_const.mul hL).intervalIntegrable _ _)
    have hRint : IntervalIntegrable (fun x => ((b:ℝ)+1)*R x) volume 0 1 := by
      exact ((continuous_const.mul hR).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub hLint hRint, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, sub_eq_zero] at H
    have ha : (a:ℝ)+1 ≠ 0 := by positivity
    have he : (∫ x in (0:ℝ)..1,L x) =
        (((b:ℝ)+1)/(a+1))*(∫ x in (0:ℝ)..1,R x) := by
      apply mul_left_cancel₀ ha
      rw [H]
      field_simp [ha]
    change (∫ x in (0:ℝ)..1,L x) = _
    rw [he]
    change (((b:ℝ)+1)/(a+1))*(∫ x in (0:ℝ)..1,x^(a+1)*(1-x)^b) = _
    rw [ih (a+1)]
    rw [show a+b.succ+1=(a+1)+b+1 by omega, Nat.factorial_succ a,Nat.factorial_succ b]
    push_cast
    field_simp [ha, (by positivity : (((a+1)+b+1).factorial:ℝ) ≠ 0)] <;> ring

/-- The beta factor needed for the double-moment representation. -/
theorem integral_scaled_natBeta (a b : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ x in (0:ℝ)..T,x^a*(T-x)^b) =
      ((a.factorial:ℝ)*b.factorial/((a+b+1).factorial:ℝ))*T^(a+b+1) := by
  let f (x : ℝ) := x^a*(T-x)^b
  have H := integral_comp_mul_right (a:=0) (b:=1) f hT.ne'
  simp only [zero_mul,one_mul,smul_eq_mul] at H
  have he (x : ℝ) : f (x*T) = T^(a+b)*(x^a*(1-x)^b) := by
    unfold f
    rw [show T-x*T = (1-x)*T by ring,mul_pow,mul_pow,pow_add]
    ring
  simp_rw [he] at H
  rw [intervalIntegral.integral_const_mul,integral_unit_natBeta] at H
  have h := congrArg (fun z : ℝ => T*z) H
  rw [← mul_assoc T T⁻¹, mul_inv_cancel₀ hT.ne',one_mul] at h
  change (∫ x in (0:ℝ)..T,f x) = _
  rw [← h, pow_succ]
  ring

#print axioms integral_scaled_natBeta

end Nuttall
