import Nuttall.DeficitILensEndpointActualExit
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitICauchyLensCircleTransition

/-! The actual three-piece endpoint lip has exactly one contact
with its own physical circle. The radial contact is taken from
the same inverse certificate and D's validated gap controls both
later branches. No new physical chart is chosen. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensEndpointActualExit

noncomputable section

set_option autoImplicit false

/-- The entire post-exit transition profile (which equals the
horizontal segment after 2*C₁*ρ) avoids the same circle. -/
theorem CauchyLensEndpointAssemblyData.transition_mem_not_circle
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ→ℂ} {R S dlo dhi K c₁ C₁ r : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hdhi : 0<dhi) (hC₁ : 2*dhi≤C₁) (upper : Bool)
    (hr : r∈Icc (C₁*E.ρ) S) :
    ‖D.Z (lensTransition E.ρ c₁ C₁ upper r)-E.chart.tip‖≠E.ρ := by
  intro hR
  let w := D.Z (lensTransition E.ρ c₁ C₁ upper r)
  have hW : w∈⋃ j : Fin 24, cauchyLensCircleCell E.chart.tip E.o E.ρ E.α E.β j := by
    rw [E.angles.physical_cells_cover E.o_unit E.ρ_pos.le]
    exact hR
  obtain ⟨j,hj⟩ := mem_iUnion.mp hW
  rw [←cauchyLensCircleCellPatch_image E.ρ_pos j] at hj
  obtain ⟨s,_,hs⟩ := hj
  have hDist := E.cell_transition_distance (c₁:=c₁) D hdhi hC₁ upper j s hr
  change E.cellPoint j s=w at hs
  rw [hs] at hDist
  change (4/5:ℝ)*E.ρ≤‖w-w‖ at hDist
  rw [sub_self,norm_zero] at hDist
  linarith only [E.ρ_pos,hDist]

/-- On each literal modelSupport, including its finite turn and
parallel continuation to the specified actual stop, the only
same-circle point is the actual exit on that bank. -/
theorem CauchyLensEndpointAssemblyData.modelSupport_circle_eq_singleton
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ→ℂ} {R S dlo dhi K c₁ C₁ rEnd : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hdhi : 0<dhi) (hc₁ : 0<c₁) (hCsmall : 2*c₁≤C₁) (hC₁ : 2*dhi≤C₁)
    (hEnd : rEnd≤S) (hCut : 2*(C₁*E.ρ)≤rEnd) (upper : Bool) :
    ∃ rExit : ℝ, 0<rExit ∧ rExit<C₁*E.ρ ∧
      (D.Z '' modelSupport E.ρ c₁ C₁ rExit rEnd upper) ∩
        {w : ℂ | ‖w-E.chart.tip‖=E.ρ}={D.Z (lensRay upper rExit)} := by
  have hC : 0<C₁ := by linarith only [hdhi,hC₁]
  have hρC : 0<C₁*E.ρ := mul_pos hC E.ρ_pos
  have hCut' : C₁*E.ρ≤S := by linarith only [hρC,hCut,hEnd]
  obtain ⟨rExit,hr₀,hrCut,_,_,hExit,_,_,hUnique⟩ :=
    physical_lens_ray_first_exit D upper hdhi hC₁ E.ρ_pos hCut'
  refine ⟨rExit,hr₀,hrCut,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨l,hl,rfl⟩,hSphere⟩
    change ‖D.Z l-E.chart.tip‖=E.ρ at hSphere
    rcases hl with (h1|h2)|h3
    · obtain ⟨r,hr,hrEq⟩ := h1
      have hRad : r∈Icc 0 S := ⟨hr₀.le.trans hr.1,hr.2.trans hCut'⟩
      have hR : r=rExit := hUnique r hRad (by rwa [hrEq])
      exact mem_singleton_iff.mpr (by rw [←hrEq,hR])
    · obtain ⟨r,hr,hrEq⟩ := h2
      exact False.elim (E.transition_mem_not_circle D hdhi hC₁ upper
        ⟨hr.1,hr.2.trans (hCut.trans hEnd)⟩ (by rwa [hrEq]))
    · obtain ⟨r,hr,hrEq⟩ := h3
      have hT := (lensTransition_right_value_D E.ρ c₁ C₁ r upper E.ρ_pos
        hc₁ hC hCsmall hr.1).1
      exact False.elim (E.transition_mem_not_circle D hdhi hC₁ upper
        ⟨by linarith only [hr.1,hρC],hr.2.trans hEnd⟩ (by rwa [hT,hrEq]))
  · intro w hw
    rw [mem_singleton_iff.mp hw]
    refine ⟨⟨lensRay upper rExit,?_,rfl⟩,hExit⟩
    exact Or.inl (Or.inl ⟨rExit,⟨le_rfl,hrCut.le⟩,rfl⟩)

end

#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.transition_mem_not_circle
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.modelSupport_circle_eq_singleton

end Nuttall.DeficitI
