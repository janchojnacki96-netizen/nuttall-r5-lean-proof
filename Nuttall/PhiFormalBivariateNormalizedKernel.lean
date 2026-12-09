import Nuttall.PhiFormalBivariateGaugeAlgebra
import Nuttall.PhiFormalBivariateLogExp
import Nuttall.PhiGeneralFormalJets
import Nuttall.PhiGeneralFormalKernelClosed

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

/-- Two formal logarithmic substitutions with their corresponding gauges. -/
def phiFormalGaugedBivariateKernel (X₀ q : ℝ) : PhiBivariate :=
  let u := (MvPowerSeries.X 0 : PhiBivariate)
  let v := (MvPowerSeries.X 1 : PhiBivariate)
  let l := phiBivariateLogStep 0
  let r := phiBivariateLogStep 1
  let E (g : PhiBivariate) := (PowerSeries.exp ℝ).subst g
  E (MvPowerSeries.C X₀*u-MvPowerSeries.C (5:ℝ)*l) *
    E (MvPowerSeries.C X₀*v-MvPowerSeries.C (5:ℝ)*r) *
    (phiFormalKernelJet (q*X₀)).subst (l+r)

set_option maxHeartbeats 1500000 in
/-- The gauged bivariate formal theta summand is exactly its
quadratic prefactor times the Gaussian already read coefficientwise. -/
theorem phiFormalGaugedBivariateKernel_eq (X₀ q : ℝ) :
    phiFormalGaugedBivariateKernel X₀ q =
      (MvPowerSeries.C (2*(q*X₀))*(1+MvPowerSeries.X 0)*(1+MvPowerSeries.X 1) -
        MvPowerSeries.C 3)*phiFormalBivariateGaussian (-(q-1)*X₀) (-q*X₀) := by
  let u : PhiBivariate := MvPowerSeries.X 0
  let v : PhiBivariate := MvPowerSeries.X 1
  let l := phiBivariateLogStep 0
  let r := phiBivariateLogStep 1
  let z := l+r
  let x := q*X₀
  let E (g : PhiBivariate) := (PowerSeries.exp ℝ).subst g
  have hl : l.constantCoeff = 0 := phiBivariateLogStep_constantCoeff 0
  have hr : r.constantCoeff = 0 := phiBivariateLogStep_constantCoeff 1
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z,hl,hr])
  let F : ℝ⟦X⟧ →ₐ[ℝ] PhiBivariate := PowerSeries.substAlgHom hz
  have hF (f : ℝ⟦X⟧) : F f = PowerSeries.subst (R:=ℝ) z f :=
    congrFun (PowerSeries.coe_substAlgHom (R:=ℝ) hz) f
  have hC (a : ℝ) : F (PowerSeries.C a) = MvPowerSeries.C a := by
    rw [hF,PowerSeries.subst_C]
  have hX : F (PowerSeries.X : ℝ⟦X⟧) = z := by rw [hF,PowerSeries.subst_X hz]
  have hexp (a : ℝ⟦X⟧) (ha : a.constantCoeff=0) :
      F (phiFormalExp a) = E (F a) := by
    simp only [hF,phiFormalExp,E]
    exact PowerSeries.subst_comp_subst_apply (R:=ℝ) (S:=ℝ) (T:=ℝ) (υ:=Fin 2)
      (PowerSeries.HasSubst.of_constantCoeff_zero' ha) hz (PowerSeries.exp ℝ)
  have hcoord : F (phiFormalCoordinate x) = MvPowerSeries.C x*((1+u)*(1+v)) := by
    have harg : F (PowerSeries.C (4:ℝ) * (PowerSeries.X : ℝ⟦X⟧)) =
        MvPowerSeries.C (4:ℝ)*z := by rw [map_mul,hC,hX]
    rw [phiFormalCoordinate, map_mul, hC, hexp _ (by simp), harg]
    change MvPowerSeries.C x * (PowerSeries.exp ℝ).subst (MvPowerSeries.C 4*z) = _
    rw [phiBivariateLogStep_exp_sum]
  have hW : F (phiFormalWeight x) = E (MvPowerSeries.C (5:ℝ)*z -
      MvPowerSeries.C x*((1+u)*(1+v)-1)) := by
    rw [phiFormalWeight,hexp _ (by simp [phiFormalCoordinate_constantCoeff]),
      map_sub,map_sub,map_mul,hC,hX,hcoord,hC,mul_sub,mul_one]
  have hk : F (phiFormalKernelJet x) =
      (MvPowerSeries.C (2*x)*((1+u)*(1+v))-MvPowerSeries.C 3) *
        E (MvPowerSeries.C (5:ℝ)*z - MvPowerSeries.C x*((1+u)*(1+v)-1)) := by
    rw [phiFormalKernelJet,phiFormalKernel_closed,map_mul,map_sub,map_mul,hC,hcoord,hC,hW,← mul_assoc]
    rw [← map_mul]
  let A := MvPowerSeries.C X₀*u-MvPowerSeries.C (5:ℝ)*l
  let B := MvPowerSeries.C X₀*v-MvPowerSeries.C (5:ℝ)*r
  let C₀ := MvPowerSeries.C (5:ℝ)*z - MvPowerSeries.C x*((1+u)*(1+v)-1)
  let P := MvPowerSeries.C (2*x)*((1+u)*(1+v))-MvPowerSeries.C (3:ℝ)
  change E A*E B*(phiFormalKernelJet x).subst z = _
  rw [← hF,hk]
  change E A*E B*(P*E C₀) = _
  calc
    _ = P*(E A*E B*E C₀) := by ring
    _ = _ := by
      rw [phiFormal_bivariate_gauge_cancel X₀ q u v l r (by simp [u]) (by simp [v]) hl hr]
      simp only [P,x,u,v,phiFormalBivariateGaussian,mul_assoc]

#print axioms phiFormalGaugedBivariateKernel_eq

end
end Nuttall
