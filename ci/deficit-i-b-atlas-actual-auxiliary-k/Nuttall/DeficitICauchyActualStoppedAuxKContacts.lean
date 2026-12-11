import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitIActualCutCircleFiniteAngles

namespace Nuttall.DeficitI
open Complex Set
open CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
noncomputable section

/-- Uniform actual K contacts for the added slit and the D stopped
carrier: one literal hit per physical circle; the two OUTWARD
rays have no K contact, since they start strictly beyond the tips.
The exact clipped lip off-K cover is a separate, explicit premise. -/
theorem exists_d8_actual_stopped_auxiliary_K_contact_set
    (C E₀ : ℝ) (hE : 0≤E₀) :
    ∃ η>0, ∀ (p : PhaseParameterVector) (X : ℝ),
    p∈saddleParamDomain C E₀ → RightAnchor C E₀ X →
    ∀ (E : Bool→CauchyLensEndpointAssemblyData) (Lip : Bool→Set ℂ),
      (∀ tip, (E tip).chart.tip=d8CircleCenter (p 0) (p 1) tip) →
      (∀ tip, (E tip).o=d8CircleRadial tip) →
      (∀ tip, (E tip).ρ≤η) →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      (∀ bank, Disjoint (Lip bank) (curvedCut (p 1) χ)) →
      ∃ Kc : Set ℂ, Kc.Finite ∧
        curvedCut (p 1) χ ∩
          ((⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) ⊆ Kc := by
  obtain ⟨η,hη,hK⟩ := exists_actual_cut_circle_singleton C E₀ hE
  refine ⟨η,hη,?_⟩
  intro p X hp hX E Lip hTip hDir hρ χ hLip
  have hCircle (tip : Bool) :
      ∃ w : ℂ, curvedCut (p 1) χ ∩ {v : ℂ | ‖v-(E tip).chart.tip‖=(E tip).ρ}={w} := by
    rw [hTip]
    exact hK p X hp hX tip (E tip).ρ (E tip).ρ_pos (hρ tip)
  choose w hw using hCircle
  let Kc := ⋃ tip : Bool, ({w tip} : Set ℂ)
  refine ⟨Kc,Set.finite_iUnion (fun tip => finite_singleton (w tip)),?_⟩
  intro z hz
  rcases hz.2 with hr|hl
  · rcases mem_iUnion.mp hr with ⟨tip,htip⟩
    rcases htip with hArc|hRay
    · have hzn : z ∈ curvedCut (p 1) χ ∩
          {v : ℂ | ‖v-(E tip).chart.tip‖=(E tip).ρ} := ⟨hz.1,hArc⟩
      rw [hw tip] at hzn
      exact mem_iUnion_of_mem tip hzn
    · obtain ⟨t,ht,rfl⟩ := hRay
      have hY := hz.1.1
      change ((E tip).outRay t).im ∈ Icc (-(p 1)) (p 1) at hY
      have ht₀ : 0≤t := ht
      have hR := (E tip).ρ_pos
      cases tip
      · have hi : ((E false).outRay t).im = -(p 1)-((E false).ρ+t) := by
          simp [CauchyLensEndpointAssemblyData.outRay,hTip,hDir,d8CircleRadial,
            d8CircleCenter,cauchyCircleOutRay,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
          <;> ring
        rw [hi] at hY
        exact False.elim (by linarith only [hY.1,ht₀,hR])
      · have hi : ((E true).outRay t).im = (p 1)+((E true).ρ+t) := by
          simp [CauchyLensEndpointAssemblyData.outRay,hTip,hDir,d8CircleRadial,
            d8CircleCenter,cauchyCircleOutRay,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
          <;> ring
        rw [hi] at hY
        exact False.elim (by linarith only [hY.2,ht₀,hR])
  · rcases mem_iUnion.mp hl with ⟨bank,hzLip⟩
    exact ((Set.disjoint_left.mp (hLip bank)) hzLip hz.1).elim

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_d8_actual_stopped_auxiliary_K_contact_set
