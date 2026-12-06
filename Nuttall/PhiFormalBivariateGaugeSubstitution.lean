import Nuttall.PhiFormalBivariateLogExp
import Nuttall.PhiGeneralBivariateJets

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

/-- Embedding the univariate gauge produces the bivariate gauge on its own axis. -/
theorem phiFormal_bivariate_gauge_axis (X₀ : ℝ) (k : Fin 2) :
    (phiGeneralGauge X₀).subst (MvPowerSeries.X k : PhiBivariate) =
      (PowerSeries.exp ℝ).subst
        (MvPowerSeries.C X₀*MvPowerSeries.X k - MvPowerSeries.C (5:ℝ)*phiBivariateLogStep k) := by
  let z : PhiBivariate := MvPowerSeries.X k
  let a : ℝ⟦X⟧ := PowerSeries.C X₀*PowerSeries.X - PowerSeries.C (5:ℝ)*phiGeneralLogStep
  have E : phiGeneralGauge X₀ = (PowerSeries.exp ℝ).subst a := by
    unfold phiGeneralGauge
    congr 1
    dsimp only [a,phiGeneralLogStep]
    rw [← mul_assoc,← map_mul]
    norm_num
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.X k
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero'
    (by simp [a,phiGeneralLogStep_constantCoeff])
  let A : ℝ⟦X⟧ →ₐ[ℝ] PhiBivariate := PowerSeries.substAlgHom hz
  have hA (f : ℝ⟦X⟧) : A f = PowerSeries.subst (R:=ℝ) z f :=
    congrFun (PowerSeries.coe_substAlgHom (R:=ℝ) hz) f
  have hC (r : ℝ) : A (PowerSeries.C r) = MvPowerSeries.C r := by
    rw [hA,PowerSeries.subst_C]
  have hX : A (PowerSeries.X : ℝ⟦X⟧) = z := by rw [hA,PowerSeries.subst_X hz]
  have hL : A phiGeneralLogStep = phiBivariateLogStep k := by rw [hA]; rfl
  change (phiGeneralGauge X₀).subst z = _
  rw [E,PowerSeries.subst_comp_subst_apply (R:=ℝ) (S:=ℝ) (T:=ℝ) (υ:=Fin 2) ha hz, ← hA]
  congr 1
  change A (PowerSeries.C X₀*PowerSeries.X - PowerSeries.C (5:ℝ)*phiGeneralLogStep) = _
  rw [map_sub,map_mul,map_mul,hC,hC,hX,hL]

/-- Substituting independently into the mixed jet is the single
univariate substitution at the sum of the two log steps. -/
theorem phiFormal_bivariate_jet_subst_logs (x : ℝ) :
    (phiFormalBivariateJet x).subst phiBivariateLogStep =
      (phiFormalKernelJet x).subst (phiBivariateLogStep 0 + phiBivariateLogStep 1) := by
  let z : PhiBivariate := MvPowerSeries.X 0 + MvPowerSeries.X 1
  have hz : PowerSeries.HasSubst z :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z])
  have hb : MvPowerSeries.HasSubst phiBivariateLogStep :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero phiBivariateLogStep_constantCoeff
  let A : PhiBivariate →ₐ[ℝ] PhiBivariate := MvPowerSeries.substAlgHom hb
  have hA (f : PhiBivariate) : A f = MvPowerSeries.subst (R:=ℝ) phiBivariateLogStep f :=
    congrFun (MvPowerSeries.coe_substAlgHom (R:=ℝ) hb) f
  have hX (k : Fin 2) : A (MvPowerSeries.X k) = phiBivariateLogStep k := by
    rw [hA,MvPowerSeries.subst_X hb]
  have H :
      ((phiFormalKernelJet x).subst z).subst phiBivariateLogStep =
        (phiFormalKernelJet x).subst (MvPowerSeries.subst phiBivariateLogStep z) := by
    exact MvPowerSeries.subst_comp_subst_apply hz.const hb (phiFormalKernelJet x)
  have hz' : MvPowerSeries.subst phiBivariateLogStep z =
      phiBivariateLogStep 0 + phiBivariateLogStep 1 := by
    rw [← hA]
    change A (MvPowerSeries.X 0 + MvPowerSeries.X 1) = _
    rw [map_add,hX,hX]
  change ((phiFormalKernelJet x).subst z).subst phiBivariateLogStep = _
  rw [H,hz']

#print axioms phiFormal_bivariate_gauge_axis
#print axioms phiFormal_bivariate_jet_subst_logs

end
end Nuttall
