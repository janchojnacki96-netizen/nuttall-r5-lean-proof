import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall

open Set MeasureTheory

/-- The integral of an absolutely summable periodization over a single
period is the integral over the full line. The proof uses the measurable
fundamental domain of the lattice Tℤ, rather than a finite duplicated
window or assumed coefficient identity. -/
theorem integral_periodization_eq_wholeLine (f : ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hf : Integrable f)
    (hi : ∀ n : ℤ, IntegrableOn (fun x : ℝ => f (x+(n:ℝ)*T)) (Ioc 0 T))
    (hs : Summable (fun n : ℤ => ∫ x in Ioc (0:ℝ) T, ‖f (x+(n:ℝ)*T)‖)) :
    (∫ x in Ioc (0:ℝ) T, ∑' n : ℤ, f (x+(n:ℝ)*T)) = ∫ x : ℝ, f x := by
  let S := Ioc (0:ℝ) T
  have hd : IsAddFundamentalDomain (AddSubgroup.zmultiples T) S volume := by
    simpa only [zero_add] using isAddFundamentalDomain_Ioc hT 0
  let e := (AddSubgroup.zmultiplesEquivInt hT.ne').symm.toEquiv
  calc
    _ = ∑' n : ℤ, ∫ x in S, f (x+(n:ℝ)*T) :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' g : AddSubgroup.zmultiples T, ∫ x in S, f (g +ᵥ x) := by
      convert e.tsum_eq (fun g : AddSubgroup.zmultiples T => ∫ x in S, f (g +ᵥ x)) using 1
      apply tsum_congr
      intro n
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      dsimp only
      change f (x+(n:ℝ)*T) = f (((e n: AddSubgroup.zmultiples T):ℝ)+x)
      rw [show ((e n: AddSubgroup.zmultiples T):ℝ)=n • T from
        AddSubgroup.coe_zmultiplesEquivInt_symm_apply hT.ne' n,zsmul_eq_mul,add_comm]
    _ = _ := (hd.integral_eq_tsum'' f hf).symm

/-- Periodic weights commute with periodization, and then the original
whole-line Fourier integral is recovered from one weighted period. -/
theorem integral_periodization_mul_periodic (f w : ℝ → ℂ) {T : ℝ} (hT : 0 < T)
    (hw : Function.Periodic w T) (hf : Integrable (fun x => f x*w x))
    (hi : ∀ n : ℤ, IntegrableOn (fun x : ℝ => f (x+(n:ℝ)*T)*w (x+(n:ℝ)*T)) (Ioc 0 T))
    (hs : Summable (fun n : ℤ => ∫ x in Ioc (0:ℝ) T, ‖f (x+(n:ℝ)*T)*w (x+(n:ℝ)*T)‖)) :
    (∫ x in Ioc (0:ℝ) T, (∑' n : ℤ, f (x+(n:ℝ)*T))*w x) = ∫ x : ℝ, f x*w x := by
  calc
    _ = ∫ x in Ioc (0:ℝ) T, ∑' n : ℤ, f (x+(n:ℝ)*T)*w (x+(n:ℝ)*T) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      dsimp only
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      rw [← zsmul_eq_mul, hw.zsmul n x]
    _ = _ := integral_periodization_eq_wholeLine (fun x => f x*w x) hT hf hi hs

#print axioms integral_periodization_eq_wholeLine
#print axioms integral_periodization_mul_periodic

end Nuttall
