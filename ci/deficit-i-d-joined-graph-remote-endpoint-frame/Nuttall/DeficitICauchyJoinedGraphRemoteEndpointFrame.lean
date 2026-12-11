import Nuttall.DeficitICauchyJoinedGraphEndpointFrame
import Nuttall.DeficitICauchyLensTurnRemoteJoined

/-! The original D27 frame and the actual remote joined half. The
near and remote height spans meet at the same indicated central
height, without placing either graph in the other tip's guard. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- Exact finite and affine-ray entries between the original frame and
the remote joined graph in its native orientation. Here yA is the
actual near C44 anchor height, and the same yC ends both true height
spans. The old local reach inequality is the one already required
for the frame versus its own joined half. -/
theorem CauchyLensEndpointAssemblyData.joined_remote_crossOperators
    (E : CauchyLensEndpointAssemblyData) (tipUpper remoteBank : Bool)
    {χ x : ℝ → ℝ}
    {yA yC eNear l r a w yR loR eR hiR BR KR : ℝ} {σ τ : ℂ}
    (hout : 0 ≤ sideSign tipUpper*E.o.im)
    (hdepth : (9/7 : ℝ)*(1+E.C)*E.ρ < sideSign tipUpper*(E.chart.tip.im-yA))
    (hNearPos : 0 < eNear)
    (hNear : yA-sideSign tipUpper*eNear = yC)
    (hRemote : yR+sideSign tipUpper*eR = yC)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let η := sideSign tipUpper
    let gR := if tipUpper then joinedPhysical l r a w E.ρ remoteBank χ x
      else fun y => joinedPhysical l r a w E.ρ remoteBank (fun z => χ (-z)) x (-y)
    CauchyRegularCurveData (d8GuardedGraphPoint gR η yR)
      (d8GuardedGraphVelocity gR η yR) (d8GuardedGraphAcceleration gR η yR)
      loR 0 eR hiR 1 KR (BR+1) →
    let v := d8GuardedGraphVelocity gR η yR
    let L := cauchyCurveArclength v 0 eR
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint gR η yR) v 0 loR hiR
    let W := cauchyCurveArclengthTangent v 0 loR hiR
    let δ := η*(E.chart.tip.im-yC)-(9/7 : ℝ)*(1+E.C)*E.ρ
    0 < δ ∧ (∀ s ∈ Icc 0 L, ∀ z ∈ E.closedEnvelope, δ ≤ ‖z-γ s‖) ∧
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
  intro η gR HG v L γ W δ
  have hη : η = 1 ∨ η = -1 := by
    change sideSign tipUpper = 1 ∨ sideSign tipUpper = -1
    cases tipUpper <;> simp [sideSign]
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hCentral : η*(yA-yC) = eNear := by
    change yA-η*eNear = yC at hNear
    rw [← hNear]
    calc
      _ = (η*η)*eNear := by ring
      _ = _ := by rw [hη₂,one_mul]
  have hδ : 0 < δ := by
    change (9/7 : ℝ)*(1+E.C)*E.ρ < η*(E.chart.tip.im-yA) at hdepth
    dsimp only [δ]
    linarith only [hdepth,hCentral,hNearPos]
  have hFin : CauchyFiniteArcData γ W L :=
    (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hInward : ∀ s ∈ Icc 0 L, 0 ≤ η*(yC-(γ s).im) :=
    d8GuardedGraph_signed_before_central hη HG hRemote
  have hgap (s : ℝ) (hs : s ∈ Icc 0 L) (z : ℂ) (hz : z ∈ E.closedEnvelope) :
      δ ≤ ‖z-γ s‖ :=
    E.joined_inward_height_gap tipUpper (y₀ := yC) (y := (γ s).im) hout (hInward s hs) hz rfl
  refine ⟨hδ,hgap,?_,?_⟩
  · intro i cap
    have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 (i.length E)) :
        δ ≤ ‖γ s-E.point i.toPiece t‖ := by
      rw [norm_sub_rev]
      exact hgap s hs _ (E.point_mem_closedEnvelope i.toPiece (by rwa [i.support E]))
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchyEndpointSeparatedArcs_both hFin (i.data E) hσ hτ hδ hsep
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
      exact hgap s hs _ (E.point_mem_closedEnvelope j ht)
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchySeparated_finite_line_both hFin hδ measurableSet_Ioi E.o_unit hσ hτ hsep
    rw [← hAff] at hTr hUr
    exact ⟨T,U,hT,hU,hTr,hUr⟩

end
end Nuttall.DeficitI
