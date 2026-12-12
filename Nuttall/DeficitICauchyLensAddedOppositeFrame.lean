import Nuttall.DeficitICauchyLensAddedOppositeTips
import Nuttall.DeficitICauchyEndpointFrameFiniteCross

/-! A true added turn/parallel against the opposite original D27
frame. The old reach bound and the same chart's remaining radius
margin separate this pair, including the whole old outward ray. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

/-- The original signed-height envelope and the actual common chart
give a positive cross gap if the old frame reach is at most b.
The reach bound may directly be obtained from
`radialReach_le_of_model_stops` and the existing D54 budget. -/
theorem CauchyLensEndpointAssemblyData.added_opposite_gap
    (E : CauchyLensEndpointAssemblyData)
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {b ρ r : ℝ} (tipUpper bank : Bool)
    (C : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper))
    (hA : A.im = sideSign tipUpper*b) (hE : E.chart.tip.im = (-sideSign tipUpper)*b)
    (hout : 0 ≤ (-sideSign tipUpper)*E.o.im)
    (hReach : E.radialReach ≤ b) (hdepth : q.V*q.S ≤ b)
    (hρ : 0 ≤ ρ) (hr : r ∈ Icc (q.C₁*ρ) q.upper)
    {z : ℂ} (hz : z ∈ E.closedEnvelope) :
    q.V*(q.S-q.upper) ≤
      ‖Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper bank) r)-z‖ := by
  let w := Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper bank) r)
  have hV : ‖w-A‖ ≤ q.V*q.upper := d8AddedLens_norm_sub_tip C hρ _ hr
  have hI := (Complex.abs_im_le_norm (w-A)).trans hV
  rw [Complex.sub_im] at hI
  change q.V*(q.S-q.upper) ≤ ‖w-z‖
  cases tipUpper
  · have hAtip : A.im = -b := by simpa [sideSign] using hA
    have hEtip : E.chart.tip.im = b := by simpa [sideSign] using hE
    have hOld := E.signed_height_of_closedEnvelope (σ := 1) (Or.inl rfl)
      (by simpa [sideSign] using hout) hz
    rw [hAtip] at hI
    simp only [one_mul,hEtip] at hOld
    have hgap : q.V*(q.S-q.upper) ≤ (z-w).im := by
      rw [Complex.sub_im]
      linarith only [(abs_le.mp hI).2,hOld,hReach,hdepth]
    exact (hgap.trans (Complex.im_le_norm (z-w))).trans_eq (norm_sub_rev z w)
  · have hAtip : A.im = b := by simpa [sideSign] using hA
    have hEtip : E.chart.tip.im = -b := by simpa [sideSign] using hE
    have hOld := E.signed_height_of_closedEnvelope (σ := -1) (Or.inr rfl)
      (by simpa [sideSign] using hout) hz
    rw [hAtip] at hI
    simp only [neg_one_mul,hEtip,neg_neg] at hOld
    have hgap : q.V*(q.S-q.upper) ≤ (w-z).im := by
      rw [Complex.sub_im]
      linarith only [(abs_le.mp hI).1,hOld,hReach,hdepth]
    exact hgap.trans (Complex.im_le_norm (w-z))

/-- A true added arclength piece against every original finite piece
and the original ray of the opposite D27 frame. Existing finite/fixed
ray adapters are applied on their exact supports with their actual
source speeds and arbitrary prescribed unit source signs. -/
theorem CauchyLensEndpointAssemblyData.added_opposite_crossOperators
    (E : CauchyLensEndpointAssemblyData)
    {q : Scales} {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ}
    {R dlo dhi K b ρ a e kOld KOld : ℝ} {σ τ : ℂ}
    (tipUpper bank : Bool)
    (D : PhysicalEndpointInverseCertificate A F R q.S dlo dhi K)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hA : A.im = sideSign tipUpper*b) (hE : E.chart.tip.im = (-sideSign tipUpper)*b)
    (hout : 0 ≤ (-sideSign tipUpper)*E.o.im)
    (hstop : ∀ j, (E.collar j).stop ≤ kOld*E.ρ)
    (hKOld : 1 ≤ KOld) (hcap : (9/8 : ℝ)*‖E.chart.linear‖*kOld ≤ KOld)
    (hsize : KOld*E.ρ ≤ b) (hdepth : q.V*q.S ≤ b)
    (hρ : 0 ≤ ρ) (ha : q.C₁*ρ ≤ a) (he : e ≤ q.upper)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper bank
    let d := q.C₁*ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    CauchyRegularCurveData (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r)) v
      (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ q.c₁ q.C₁ j) (d/2) a e q.S
      ((7/8 : ℝ)*dhi⁻¹) (d8LensTurnAccelCap dlo K ρ q.C₁) (d8LensTurnSpeedCap dlo) →
    let L := cauchyCurveArclength v a e
    let γ := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      v a (d/2) q.S
    let w := cauchyCurveArclengthTangent v a (d/2) q.S
    let δ := q.V*(q.S-q.upper)
    (∀ i : CauchyEndpointFinitePiece,
      let cap := √(L*i.length E)/(2*Real.pi*δ)
      ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
        CauchyEndpointBlockRep (Icc 0 L) (E.support i.toPiece)
          γ (E.point i.toPiece) (E.velocity i.toPiece) σ T ∧
        CauchyEndpointBlockRep (E.support i.toPiece) (Icc 0 L)
          (E.point i.toPiece) γ w τ U) ∧
    (let r : CauchyLensEndpointPiece := .inr none
     let cap := √(4*L/δ)/(2*Real.pi)
     ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
       CauchyEndpointBlockRep (Icc 0 L) (E.support r) γ (E.point r) (E.velocity r) σ T ∧
       CauchyEndpointBlockRep (E.support r) (Icc 0 L) (E.point r) γ w τ U) := by
  intro j d v H L γ w δ
  have hReach := (E.radialReach_le_of_model_stops hstop hKOld hcap).trans hsize
  have hδ : 0 < δ := by
    dsimp only [δ]
    apply mul_pos q.V_pos
    unfold Scales.upper
    linarith only [q.t₁_lt_S]
  have hL : CauchyFiniteArcData γ w L := H.arclengthParam.toFiniteArcData
  have hgap (s : ℝ) (hs : s ∈ Icc 0 L) {z : ℂ} (hz : z ∈ E.closedEnvelope) :
      δ ≤ ‖γ s-z‖ := by
    let i := cauchyCurveArclengthInv v a (d/2) q.S s
    have hi : i ∈ Icc a e := H.inverse_mem hs
    change δ ≤ ‖D.Z (lensTransition ρ q.c₁ q.C₁ j i)-z‖
    exact E.added_opposite_gap tipUpper bank C hA hE hout hReach hdepth hρ
      ⟨ha.trans hi.1,hi.2.trans he⟩ hz
  constructor
  · intro i cap
    have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 (i.length E)) :
        δ ≤ ‖γ s-E.point i.toPiece t‖ :=
      hgap s hs (E.point_mem_closedEnvelope i.toPiece (by rwa [i.support E]))
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchyEndpointSeparatedArcs_both hL (i.data E) hσ hτ hδ hsep
    exact ⟨T,U,hT,hU,by simpa only [i.support E] using hTr,by simpa only [i.support E] using hUr⟩
  · intro r cap
    have hAff : E.outRay = cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o := by
      funext t
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
      push_cast
      ring
    have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
        δ ≤ ‖cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o t-γ s‖ := by
      rw [← hAff,norm_sub_rev]
      exact hgap s hs (E.point_mem_closedEnvelope r ht)
    obtain ⟨T,U,hT,hU,hTr,hUr⟩ :=
      cauchySeparated_finite_line_both hL hδ measurableSet_Ioi E.o_unit hσ hτ hsep
    rw [← hAff] at hTr hUr
    exact ⟨T,U,hT,hU,hTr,hUr⟩

end
end Nuttall.DeficitI
