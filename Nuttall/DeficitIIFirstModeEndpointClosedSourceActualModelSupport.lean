import Nuttall.DeficitIActualEndpointProfileMarksAndNativeImage
import Nuttall.DeficitIIFirstModeEndpointWholeModelTube

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open LensActualEndpointSupport LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- All three refined endpoint labels embed in the same model support with
its literal collar entrance and its literal parallel stop. -/
theorem firstMode_refined_endpoint_closed_source_mem_actual_model_support
    (G : D10ActualStoppedContour)
    (tip right : Bool) (piece : Option Bool) (ρ : ℝ) (stop : Bool → Bool → ℝ)
    {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hCollar : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*ρ)
    (j : D8StoppedArcIndex G.E G.N G.R)
    (hParent : j.1 = actualEndpointProfileParent tip right piece) (w : ℂ)
    (hw : w ∈ (d10StoppedSource G.E G.N G.R j).closedSource) :
    w ∈ (G.E tip).chart.Z '' modelSupport ρ G.Q.c₁ G.Q.C₁
      ((G.E tip).collar (endpointLensUpper tip right)).start (stop tip right)
      (endpointLensUpper tip right) := by
   obtain ⟨z,hz,hEq⟩ := actual_refined_endpoint_profile_closed_model_image G.E G.N G.R
     ρ G.Q.c₁ G.Q.C₁ stop tip right piece N hCollar j hParent hw
   refine ⟨z,?_,hEq⟩
   change z ∈ ((lensRay (endpointLensUpper tip right) ''
       Icc ((G.E tip).collar (endpointLensUpper tip right)).start (G.Q.C₁*ρ)) ∪
       (lensTransition ρ G.Q.c₁ G.Q.C₁ (endpointLensUpper tip right) ''
         Icc (G.Q.C₁*ρ) (2*(G.Q.C₁*ρ)))) ∪
       (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) ''
         Icc (2*(G.Q.C₁*ρ)) (stop tip right))
   cases piece with
   | none => exact Or.inl (Or.inl hz)
   | some k =>
     cases k
     · exact Or.inl (Or.inr hz)
     · exact Or.inr hz

end
end Nuttall.DeficitII
