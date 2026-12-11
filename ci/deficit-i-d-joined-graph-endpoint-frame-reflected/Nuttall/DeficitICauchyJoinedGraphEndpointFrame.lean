import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyEndpointFrameFiniteCross

/-! The original D27 frame and the actual joined graph inward of
its same endpoint anchor. The disk envelope is only a height
estimate; the operators use the genuine source pieces. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- Signed height separates the original frame from the inward graph.
The remaining gap depends explicitly on the true anchor depth and the
old frame reach. No uniform lower bound is inferred from the guard. -/
theorem CauchyLensEndpointAssemblyData.joined_inward_height_gap
    (E : CauchyLensEndpointAssemblyData) (tipUpper : Bool) {y₀ y : ℝ}
    (hout : 0 ≤ sideSign tipUpper*E.o.im) (hy : 0 ≤ sideSign tipUpper*(y₀-y))
    {z p : ℂ} (hz : z ∈ E.closedEnvelope) (hp : p.im = y) :
    sideSign tipUpper*(E.chart.tip.im-y₀)-(9/7 : ℝ)*(1+E.C)*E.ρ ≤ ‖z-p‖ := by
  have hσ : sideSign tipUpper = 1 ∨ sideSign tipUpper = -1 := by
    cases tipUpper <;> simp [sideSign]
  have hOld := E.signed_height_of_closedEnvelope hσ hout hz
  have hReach := E.radialReach_le_of_frame_length
  have hproj : sideSign tipUpper*(E.chart.tip.im-y₀)-(9/7 : ℝ)*(1+E.C)*E.ρ ≤
      sideSign tipUpper*(z-p).im := by
    rw [Complex.sub_im,hp]
    linarith only [hOld,hReach,hy]
  refine hproj.trans ?_
  rcases hσ with hs | hs
  · simpa only [hs,one_mul] using Complex.im_le_norm (z-p)
  · simpa only [hs,neg_one_mul] using
      (neg_le_abs (z-p).im).trans (Complex.abs_im_le_norm (z-p))

/-- The signed-height frame argument depends on the actual regular
physical graph, not on the formula used to construct that graph. -/
theorem CauchyLensEndpointAssemblyData.joined_inward_graph_crossOperators
    (E : CauchyLensEndpointAssemblyData) (tipUpper : Bool) (g : ℝ → ℝ)
    {y₀ loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (hout : 0 ≤ sideSign tipUpper*E.o.im)
    (hdepth : (9/7 : ℝ)*(1+E.C)*E.ρ < sideSign tipUpper*(E.chart.tip.im-y₀))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let η := -sideSign tipUpper
    CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      loG 0 eG hiG 1 KG (BG+1) →
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v 0 eG
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v 0 loG hiG
    let W := cauchyCurveArclengthTangent v 0 loG hiG
    let δ := sideSign tipUpper*(E.chart.tip.im-y₀)-(9/7 : ℝ)*(1+E.C)*E.ρ
    (∀ i : CauchyEndpointFinitePiece,
      let cap := √(L*i.length E)/(2*Real.pi*δ)
      ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
        CauchyEndpointBlockRep (Icc 0 L) (E.support i.toPiece)
          γ (E.point i.toPiece) (E.velocity i.toPiece) σ T ∧
        CauchyEndpointBlockRep (E.support i.toPiece) (Icc 0 L)
          (E.point i.toPiece) γ W τ U) ∧
    (let j : CauchyLensEndpointPiece := .inr none
     let cap := √(4*L/δ)/(2*Real.pi)
     ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
       CauchyEndpointBlockRep (Icc 0 L) (E.support j) γ (E.point j) (E.velocity j) σ T ∧
       CauchyEndpointBlockRep (E.support j) (Icc 0 L) (E.point j) γ W τ U) := by
  intro η H v L γ W δ
  have hsign : sideSign tipUpper = 1 ∨ sideSign tipUpper = -1 := by
    cases tipUpper <;> simp [sideSign]
  have hη : η = 1 ∨ η = -1 := by
    rcases hsign with h | h
    · exact Or.inr (by simp only [η,h])
    · exact Or.inl (by simp only [η,h,neg_neg])
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hδ : 0 < δ := sub_pos.mpr hdepth
  have hL : CauchyFiniteArcData γ W L :=
    (d8GuardedGraph_finiteArclength hη H).1.toFiniteArcData
  have hgap (s : ℝ) (hs : s ∈ Icc 0 L) {z : ℂ} (hz : z ∈ E.closedEnvelope) :
      δ ≤ ‖z-γ s‖ := by
    let t := cauchyCurveArclengthInv v 0 loG hiG s
    let y := y₀+η*t
    have ht : t ∈ Icc 0 eG := H.inverse_mem hs
    have hy : 0 ≤ sideSign tipUpper*(y₀-y) := by
      have hEq : sideSign tipUpper*(y₀-y) = t := by
        have hηNeg : sideSign tipUpper = -η := by simp only [η,neg_neg]
        rw [hηNeg]
        change (-η)*(y₀-(y₀+η*t)) = t
        calc
          _ = (η*η)*t := by ring
          _ = _ := by rw [hη₂,one_mul]
      rw [hEq]
      exact ht.1
    have hγ : (γ s).im = y := d8GuardedGraphPoint_im g η y₀ t
    exact E.joined_inward_height_gap tipUpper hout hy hz hγ
  constructor
  · intro i cap
    have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 (i.length E)) :
        δ ≤ ‖γ s-E.point i.toPiece t‖ := by
      rw [norm_sub_rev]
      exact hgap s hs (E.point_mem_closedEnvelope i.toPiece (by rwa [i.support E]))
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchyEndpointSeparatedArcs_both hL (i.data E) hσ hτ hδ hsep
    exact ⟨T,U,hT,hU,by simpa only [i.support E] using hTr,by simpa only [i.support E] using hUr⟩
  · intro j cap
    have hAff : E.outRay = cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o := by
      funext t
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
      push_cast
      ring
    have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
        δ ≤ ‖cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o t-γ s‖ := by
      rw [← hAff]
      exact hgap s hs (E.point_mem_closedEnvelope j ht)
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchySeparated_finite_line_both hL hδ measurableSet_Ioi E.o_unit hσ hτ hsep
    rw [← hAff] at hTr hUr
    exact ⟨T,U,hT,hU,hTr,hUr⟩

/-- Both actual arclength rows between one inward guarded graph
and each old finite D27 piece, as well as its exact outward ray.
Smallness of the original frame relative to the *actual* anchor
depth is explicit. Source signs are independent. -/
theorem CauchyLensEndpointAssemblyData.joined_inward_crossOperators
    (E : CauchyLensEndpointAssemblyData) (tipUpper bank : Bool)
    {χ x : ℝ → ℝ} {y₀ l r a w loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (hout : 0 ≤ sideSign tipUpper*E.o.im)
    (hdepth : (9/7 : ℝ)*(1+E.C)*E.ρ < sideSign tipUpper*(E.chart.tip.im-y₀))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let η := -sideSign tipUpper
    let g := joinedPhysical l r a w E.ρ bank χ x
    CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      loG 0 eG hiG 1 KG (BG+1) →
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v 0 eG
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v 0 loG hiG
    let W := cauchyCurveArclengthTangent v 0 loG hiG
    let δ := sideSign tipUpper*(E.chart.tip.im-y₀)-(9/7 : ℝ)*(1+E.C)*E.ρ
    (∀ i : CauchyEndpointFinitePiece,
      let cap := √(L*i.length E)/(2*Real.pi*δ)
      ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
        CauchyEndpointBlockRep (Icc 0 L) (E.support i.toPiece)
          γ (E.point i.toPiece) (E.velocity i.toPiece) σ T ∧
        CauchyEndpointBlockRep (E.support i.toPiece) (Icc 0 L)
          (E.point i.toPiece) γ W τ U) ∧
    (let j : CauchyLensEndpointPiece := .inr none
     let cap := √(4*L/δ)/(2*Real.pi)
     ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
       CauchyEndpointBlockRep (Icc 0 L) (E.support j) γ (E.point j) (E.velocity j) σ T ∧
       CauchyEndpointBlockRep (E.support j) (Icc 0 L) (E.point j) γ W τ U) :=
  E.joined_inward_graph_crossOperators tipUpper (joinedPhysical l r a w E.ρ bank χ x)
    hout hdepth hσ hτ

/-- The actual upper endpoint uses the reflected inward guard.
This specialization keeps its true physical arclength and signs. -/
theorem CauchyLensEndpointAssemblyData.joined_inward_reflectedUpper_crossOperators
    (E : CauchyLensEndpointAssemblyData) (bank : Bool)
    {χ x : ℝ → ℝ} {y₀ l r a w loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (hout : 0 ≤ sideSign true*E.o.im)
    (hdepth : (9/7 : ℝ)*(1+E.C)*E.ρ < sideSign true*(E.chart.tip.im-y₀))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let η := -sideSign true
    let g := fun y => joinedPhysical l r a w E.ρ bank (fun z => χ (-z)) x (-y)
    CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      loG 0 eG hiG 1 KG (BG+1) →
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v 0 eG
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v 0 loG hiG
    let W := cauchyCurveArclengthTangent v 0 loG hiG
    let δ := sideSign true*(E.chart.tip.im-y₀)-(9/7 : ℝ)*(1+E.C)*E.ρ
    (∀ i : CauchyEndpointFinitePiece,
      let cap := √(L*i.length E)/(2*Real.pi*δ)
      ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
        CauchyEndpointBlockRep (Icc 0 L) (E.support i.toPiece)
          γ (E.point i.toPiece) (E.velocity i.toPiece) σ T ∧
        CauchyEndpointBlockRep (E.support i.toPiece) (Icc 0 L)
          (E.point i.toPiece) γ W τ U) ∧
    (let j : CauchyLensEndpointPiece := .inr none
     let cap := √(4*L/δ)/(2*Real.pi)
     ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
       CauchyEndpointBlockRep (Icc 0 L) (E.support j) γ (E.point j) (E.velocity j) σ T ∧
       CauchyEndpointBlockRep (E.support j) (Icc 0 L) (E.point j) γ W τ U) :=
  E.joined_inward_graph_crossOperators true
    (fun y => joinedPhysical l r a w E.ρ bank (fun z => χ (-z)) x (-y)) hout hdepth hσ hτ

end
end Nuttall.DeficitI
