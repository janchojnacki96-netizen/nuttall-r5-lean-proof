import Nuttall.FourierPeriodizedIntegral

namespace Nuttall

open Set MeasureTheory

/-- Integrability on the line alone suffices for the periodization
identity used for a Fourier coefficient. Finiteness of the sum of
absolute integrals comes from the partition into lattice translates. -/
theorem integral_periodization_eq_wholeLine_of_integrable
    (f : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (hf : Integrable f) :
    (∫ x in Ioc (0:ℝ) T, ∑' n : ℤ, f (x+(n:ℝ)*T)) = ∫ x : ℝ, f x := by
  let S := Ioc (0:ℝ) T
  have hd : IsAddFundamentalDomain (AddSubgroup.zmultiples T) S volume := by
    simpa only [zero_add] using isAddFundamentalDomain_Ioc hT 0
  let e := (AddSubgroup.zmultiplesEquivInt hT.ne').symm.toEquiv
  have hnorm :
      (∑' n : ℤ, ∫⁻ x in S, ‖f (x+(n:ℝ)*T)‖ₑ) = ∫⁻ x : ℝ, ‖f x‖ₑ := by
    rw [hd.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
    convert e.tsum_eq (fun g : AddSubgroup.zmultiples T => ∫⁻ x in S, ‖f (g +ᵥ x)‖ₑ) using 1
    apply tsum_congr
    intro n
    have H (x : ℝ) : (e n : AddSubgroup.zmultiples T) +ᵥ x = x+(n:ℝ)*T := by
      change ((e n: AddSubgroup.zmultiples T):ℝ)+x = _
      rw [show ((e n: AddSubgroup.zmultiples T):ℝ)=n • T from
        AddSubgroup.coe_zmultiplesEquivInt_symm_apply hT.ne' n,zsmul_eq_mul,add_comm]
    simp_rw [H]
  have hM (n : ℤ) :
      AEStronglyMeasurable (fun x : ℝ => f (x+(n:ℝ)*T)) (volume.restrict S) :=
    (hf.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume ((n:ℝ)*T))).restrict
  calc
    _ = ∑' n : ℤ, ∫ x in S, f (x+(n:ℝ)*T) := by
      apply integral_tsum hM
      rw [hnorm]
      exact hf.hasFiniteIntegral.ne
    _ = ∑' g : AddSubgroup.zmultiples T, ∫ x in S, f (g +ᵥ x) := by
      convert e.tsum_eq (fun g : AddSubgroup.zmultiples T => ∫ x in S, f (g +ᵥ x)) using 1
      apply tsum_congr
      intro n
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      change f (x+(n:ℝ)*T) = f (((e n: AddSubgroup.zmultiples T):ℝ)+x)
      rw [show ((e n: AddSubgroup.zmultiples T):ℝ)=n • T from
        AddSubgroup.coe_zmultiplesEquivInt_symm_apply hT.ne' n,zsmul_eq_mul,add_comm]
    _ = _ := (hd.integral_eq_tsum'' f hf).symm

theorem integral_periodization_mul_periodic_of_integrable
    (f w : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (hw : Function.Periodic w T)
    (hf : Integrable (fun x => f x*w x)) :
    (∫ x in Ioc (0:ℝ) T, (∑' n : ℤ, f (x+(n:ℝ)*T))*w x) = ∫ x : ℝ, f x*w x := by
  calc
    _ = ∫ x in Ioc (0:ℝ) T, ∑' n : ℤ, f (x+(n:ℝ)*T)*w (x+(n:ℝ)*T) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      dsimp only
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      rw [← zsmul_eq_mul,hw.zsmul n x]
    _ = _ := integral_periodization_eq_wholeLine_of_integrable (fun x => f x*w x) hT hf

#print axioms integral_periodization_mul_periodic_of_integrable

end Nuttall
