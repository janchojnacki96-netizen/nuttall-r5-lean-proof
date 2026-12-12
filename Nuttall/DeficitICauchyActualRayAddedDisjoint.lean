import Nuttall.DeficitICauchyLensEndpointCarrier
import Nuttall.DeficitICauchyLensRayTransition

/-! No incidences between the genuine outward ray and the two
post-collar native lens parents of its own endpoint, with the same
physical transition and exact stopped radial interval. This is a
closed-carrier statement, including the actual ray attachment. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

theorem ray_closed_disjoint_transition_image
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ a b : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hLinear : E.chart.linear = D.Z₁ 0) (hdhi : 0 < dhi)
    (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (bank : Bool) (ha : C₁*E.ρ ≤ a) (hb : b ≤ S) :
    Disjoint (E.analyticSource (.inr none)).closedSource
      (D.Z '' (lensTransition E.ρ c₁ C₁ bank '' Icc a b)) := by
  rw [E.ray_closedSource,Set.disjoint_left]
  rintro z ⟨t,ht,htz⟩ ⟨w,⟨r,hr,rfl⟩,hrz⟩
  have hr' : r ∈ Icc (C₁*E.ρ) S := ⟨ha.trans hr.1,hr.2.trans hb⟩
  have ht₀ : 0 ≤ t := ht
  have H := E.ray_transition_distance D hLinear hdhi hc hC hSmall bank hr' ht₀
  rw [htz,hrz,sub_self,norm_zero] at H
  have hr₀ : 0 ≤ r := (mul_nonneg hC.le E.ρ_pos.le).trans hr'.1
  have hMargin : 0 ≤ (3/8 : ℝ)*‖D.Z₁ 0‖*r := by positivity
  linarith only [H,E.ρ_pos,ht₀,hMargin]

theorem ray_closed_disjoint_parallel_image
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hLinear : E.chart.linear = D.Z₁ 0) (hdhi : 0 < dhi)
    (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (bank : Bool) (hStop : stop ≤ S) :
    Disjoint (E.analyticSource (.inr none)).closedSource
      (D.Z '' (lensHorizontal (c₁*E.ρ) bank '' Icc (2*(C₁*E.ρ)) stop)) := by
  have hd : 0 ≤ C₁*E.ρ := mul_nonneg hC.le E.ρ_pos.le
  have hA : C₁*E.ρ ≤ 2*(C₁*E.ρ) := by linarith only [hd]
  apply (E.ray_closed_disjoint_transition_image D hLinear hdhi hc hC hSmall bank hA hStop).mono
    (Subset.rfl)
  apply Set.image_mono
  rintro w ⟨t,ht,rfl⟩
  refine ⟨t,ht,?_⟩
  exact (lensTransition_right_value_D E.ρ c₁ C₁ t bank E.ρ_pos hc hC hSmall ht.1).1

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData
