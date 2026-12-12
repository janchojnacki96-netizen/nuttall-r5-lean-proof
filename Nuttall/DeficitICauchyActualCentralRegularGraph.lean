import Nuttall.DeficitICauchyActualReferenceRegularGraph
import Nuttall.DeficitIRightStripGlobalGraphRegular

/-! Genuine arclength input for the central physical translated graph.
It uses the actual global zero graph, not a new regularity assumption. -/

noncomputable section

open Complex Set Filter
open scoped Topology
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.RightStripGlobalGraphRegular

namespace Nuttall.DeficitI

/-- Both central lips are literal constant horizontal translates of
the same actual phase zero graph. Its original true jets and fixed
uniform slope/curvature inputs survive unchanged for any compact
subinterval strictly inside the actual physical tip heights. -/
theorem d8ActualCentralTranslate_uniform_regularGraph
    {C E X : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X) :
    ∃ B₁>0, ∃ B₂>0, ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      ∀ {l r : ℝ}, -(p 1) < l → l ≤ r → r < p 1 → ∀ (right : Bool) (ρ : ℝ),
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let G := fun y => χ y+sideSign right*ρ
      CauchyRegularCurveData (graphPoint G)
        (fun y => ((deriv G y : ℝ) : ℂ)+Complex.I)
        (fun y => ((deriv (deriv G) y : ℝ) : ℂ))
        (-(p 1)) l r (p 1) 1 B₂ (B₁+1) := by
  obtain ⟨B₁,hB₁,B₂,hB₂,H⟩ := exists_uniform_closedZeroCoordinate_interior_jet hE hX
  refine ⟨B₁,hB₁,B₂,hB₂,?_⟩
  intro p hp l r hl hlr hr right ρ χ G
  have H₀ := saddleParamDomain_inputs hE hp
  have haX : p 0 < X := by linarith only [H₀.2.1,hX.1,endpointRMax_pos C]
  have hAna (y : ℝ) (hy : y ∈ Ioo (-(p 1)) (p 1)) : AnalyticAt ℝ χ y :=
    closedZeroCoordinate_analyticAt H₀.1 haX (hX.2 p hp) hy
  have hG (y : ℝ) (hy : y ∈ Ioo (-(p 1)) (p 1)) : HasDerivAt G (deriv χ y) y :=
    ((hAna y hy).differentiableAt.hasDerivAt).add_const _
  have hGe (y : ℝ) (hy : y ∈ Ioo (-(p 1)) (p 1)) :
      deriv G =ᶠ[𝓝 y] deriv χ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact (hG z hz).deriv
  have hJet (y : ℝ) (hy : y ∈ Ioo (-(p 1)) (p 1)) :
      HasDerivAt (deriv G) (deriv (deriv χ) y) y :=
    ((hAna y hy).deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq (hGe y hy)
  have hin (y : ℝ) (hy : y ∈ Icc l r) : y ∈ Ioo (-(p 1)) (p 1) :=
    ⟨hl.trans_le hy.1,hy.2.trans_lt hr⟩
  refine d8HeightGraph_regular_of_trueJets hl hlr hr (fun y hy => ?_) ?_ ?_
  · exact ⟨(hG y hy).differentiableAt.hasDerivAt,(hJet y hy).differentiableAt.hasDerivAt⟩
  · intro y hy
    rw [(hG y (hin y hy)).deriv]
    exact (H hp y (hin y hy)).2.1
  · intro y hy
    rw [(hJet y (hin y hy)).deriv]
    exact (H hp y (hin y hy)).2.2

end Nuttall.DeficitI
