import Nuttall.PhiFormalExpAdd
import Nuttall.PhiGeneralLogGauge

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

abbrev PhiBivariate := MvPowerSeries (Fin 2) ℝ

/-- The two logarithmic steps are obtained by independent embeddings
of the same one-variable power series. -/
def phiBivariateLogStep (k : Fin 2) : PhiBivariate :=
  phiGeneralLogStep.subst (MvPowerSeries.X k : PhiBivariate)

theorem phiBivariateLogStep_constantCoeff (k : Fin 2) :
    (phiBivariateLogStep k).constantCoeff = 0 := by
  rw [phiBivariateLogStep,PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
    phiGeneralLogStep_constantCoeff,map_zero]

set_option maxHeartbeats 1000000 in
theorem phiBivariateLogStep_exp_each (k : Fin 2) :
    (PowerSeries.exp ℝ).subst (MvPowerSeries.C (4:ℝ)*phiBivariateLogStep k) =
      1+MvPowerSeries.X k := by
  let z : PhiBivariate := MvPowerSeries.X k
  let a : ℝ⟦X⟧ := PowerSeries.C (4:ℝ)*phiGeneralLogStep
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.X k
  have ha : PowerSeries.HasSubst a :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a,phiGeneralLogStep_constantCoeff])
  let F : ℝ⟦X⟧ →ₐ[ℝ] PhiBivariate := PowerSeries.substAlgHom hz
  have hF (f : ℝ⟦X⟧) : F f = PowerSeries.subst (R:=ℝ) z f :=
    congrFun (PowerSeries.coe_substAlgHom (R:=ℝ) hz) f
  have hC (r : ℝ) : F (PowerSeries.C r) = MvPowerSeries.C r := by
    rw [hF,PowerSeries.subst_C]
  have hX : F (PowerSeries.X : ℝ⟦X⟧) = z := by
    rw [hF,PowerSeries.subst_X hz]
  have haMap : F a = MvPowerSeries.C (4:ℝ)*phiBivariateLogStep k := by
    change F (PowerSeries.C (4:ℝ)*phiGeneralLogStep) = _
    rw [map_mul,hC,hF]
    rfl
  have hcomp :
      F ((PowerSeries.exp ℝ).subst a) = (PowerSeries.exp ℝ).subst (F a) := by
    simp only [hF]
    exact PowerSeries.subst_comp_subst_apply (R:=ℝ) (S:=ℝ) (T:=ℝ) (υ:=Fin 2) ha hz
      (PowerSeries.exp ℝ)
  calc
    _ = (PowerSeries.exp ℝ).subst (F a) :=
      congrArg (fun w : PhiBivariate => (PowerSeries.exp ℝ).subst w) haMap.symm
    _ = F ((PowerSeries.exp ℝ).subst a) := hcomp.symm
    _ = F (1 + PowerSeries.X : ℝ⟦X⟧) :=
      congrArg F phiGeneralLogStep_exp_inverse
    _ = _ := by rw [map_add,map_one,hX]

/-- The exponential coordinate of the sum of the two log steps
is the product of the two affine coordinates. -/
theorem phiBivariateLogStep_exp_sum :
    (PowerSeries.exp ℝ).subst (MvPowerSeries.C (4:ℝ) *
      (phiBivariateLogStep 0 + phiBivariateLogStep 1)) =
      (1+MvPowerSeries.X (0:Fin 2))*(1+MvPowerSeries.X (1:Fin 2)) := by
  rw [mul_add]
  rw [phiFormalExp_add_mv _ _ (by simp [phiBivariateLogStep_constantCoeff])
    (by simp [phiBivariateLogStep_constantCoeff])]
  rw [phiBivariateLogStep_exp_each,phiBivariateLogStep_exp_each]

#print axioms phiBivariateLogStep_exp_sum

end
end Nuttall
