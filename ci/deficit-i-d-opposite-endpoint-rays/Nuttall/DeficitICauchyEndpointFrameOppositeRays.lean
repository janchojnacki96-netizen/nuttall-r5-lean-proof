import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitICauchyCircleRayBlock

/-! The two infinite vertical rays of the opposite physical D27 frames.
The common circle radius gives the exact already-verified opposite-ray
model. Its bound is a weighted Schur bound, not a square-kernel bound. -/

namespace Nuttall.DeficitI

open Complex Set

noncomputable section

/-- The two normalized cross-ray blocks in the original D27 slots.
The source signs are independent of the target; both operators have norm
at most one half. The common radius is the one used on the physical contour. -/
theorem d8PhysicalEndpointFrames_ray_crossOperators
    (U L : CauchyLensEndpointAssemblyData) (a b ρ : ℝ) (hb : 0 ≤ b)
    (hUρ : U.ρ = ρ) (hLρ : L.ρ = ρ)
    (hUtip : U.chart.tip = d8CircleCenter a b true)
    (hLtip : L.chart.tip = d8CircleCenter a b false)
    (hUo : U.o = I) (hLo : L.o = -I)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let r : CauchyLensEndpointPiece := .inr none
    ∃ T V : CauchyArcOp, ‖T‖ ≤ 1/2 ∧ ‖V‖ ≤ 1/2 ∧
      CauchyEndpointBlockRep (U.support r) (L.support r)
        (U.point r) (L.point r) (L.velocity r) σ T ∧
      CauchyEndpointBlockRep (L.support r) (U.support r)
        (L.point r) (U.point r) (U.velocity r) τ V := by
  intro r
  have hρ : 0 ≤ ρ := by rw [← hUρ]; exact U.ρ_pos.le
  have hbρ : 0 ≤ b+ρ := add_nonneg hb hρ
  have hUray : U.outRay = d8CircleRay a b ρ true := by
    unfold CauchyLensEndpointAssemblyData.outRay d8CircleRay
    simp only [hUtip, hUρ, hUo, d8CircleRadial]
  have hLray : L.outRay = d8CircleRay a b ρ false := by
    unfold CauchyLensEndpointAssemblyData.outRay d8CircleRay
    simp only [hLtip, hLρ, hLo, d8CircleRadial]
  obtain ⟨T,hT,hTrep⟩ :=
    d8CR_opposite_boundary a b ρ hbρ (p := true) (q := false) (by decide) hσ
  obtain ⟨V,hV,hVrep⟩ :=
    d8CR_opposite_boundary a b ρ hbρ (p := false) (q := true) (by decide) hτ
  refine ⟨T,V,hT,hV,?_,?_⟩
  · change CauchyEndpointBlockRep (Ioi 0) (Ioi 0)
      U.outRay L.outRay (fun _ => L.o) σ T
    simpa only [CauchyEndpointBlockRep, hUray, hLray, hLo, d8CircleRadial] using hTrep
  · change CauchyEndpointBlockRep (Ioi 0) (Ioi 0)
      L.outRay U.outRay (fun _ => U.o) τ V
    simpa only [CauchyEndpointBlockRep, hUray, hLray, hUo, d8CircleRadial] using hVrep

/-- Both physical vertical pieces are oriented upward. The lower outward
parameter goes down and therefore has source sign `-1`, whereas the
upper outward parameter already goes up and has source sign `1`. -/
theorem d8PhysicalEndpointFrames_ray_crossOperators_upward
    (U L : CauchyLensEndpointAssemblyData) (a b ρ : ℝ) (hb : 0 ≤ b)
    (hUρ : U.ρ = ρ) (hLρ : L.ρ = ρ)
    (hUtip : U.chart.tip = d8CircleCenter a b true)
    (hLtip : L.chart.tip = d8CircleCenter a b false)
    (hUo : U.o = I) (hLo : L.o = -I) :
    let r : CauchyLensEndpointPiece := .inr none
    ∃ T V : CauchyArcOp, ‖T‖ ≤ 1/2 ∧ ‖V‖ ≤ 1/2 ∧
      CauchyEndpointBlockRep (U.support r) (L.support r)
        (U.point r) (L.point r) (L.velocity r) (-1 : ℂ) T ∧
      CauchyEndpointBlockRep (L.support r) (U.support r)
        (L.point r) (U.point r) (U.velocity r) (1 : ℂ) V :=
  d8PhysicalEndpointFrames_ray_crossOperators U L a b ρ hb hUρ hLρ hUtip hLtip hUo hLo
    (σ := -1) (τ := 1) (by simp) (by simp)

end
end Nuttall.DeficitI
