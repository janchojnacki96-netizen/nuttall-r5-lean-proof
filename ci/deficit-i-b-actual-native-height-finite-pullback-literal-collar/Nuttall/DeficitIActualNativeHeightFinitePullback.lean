import Nuttall.DeficitIActualNativeTurnCellRadialGate
import Nuttall.DeficitIActualTurnFiniteParameterEventMarks
import Nuttall.DeficitIActualNativeCircleHeightEventMarks

namespace Nuttall.DeficitI
open Complex Set LensCommonCollar LensEndpointAngles
noncomputable section

set_option maxHeartbeats 1400000 in
/-- Pull shared levels to the unchanged D9 child of a genuine radial
turn using its proved shifted native arclength inverse. Repeated
heights on a folded turn do NOT require height injectivity. -/
theorem actual_native_turn_cell_finite_height_pullback
    {Q : LensCommonCollar.Scales} {B : ℂ} {F F₁ F₂ : ℂ→ℂ} {dlo dhi σ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate B F Q.R Q.S dlo dhi Q.K)
    (CD : LensCommonCollar.Chart Q B (fun z => F (z-B)) F₁ F₂ D.Z D.Z₁ σ)
    (side : Bool) (hρ : 0<ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(Q.C₁*ρ)<Q.S)
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (bank tip : Bool) (i : Fin (R bank (Sum.inl (tip,false))).cells.count)
    (hLiteral : (R bank (Sum.inl (tip,false))).StoppedRadialLiteral D side false
      ρ Q.c₁ Q.C₁ (2*(Q.C₁*ρ))) {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let j : D8StoppedArcIndex E M R := ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    (A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels).Finite := by
  intro j A
  let W := R bank (Sum.inl (tip,false))
  let a := Q.C₁*ρ
  let b := 2*a
  let P := fun t : ℝ => D.Z (lensTransition ρ Q.c₁ Q.C₁ side t)
  let y := fun t : ℝ => (P t).im
  let w := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ side
  let rad := fun s : ℝ => cauchyCurveArclengthInv w a (a/2) Q.S (W.start i+s)
  have hC : 0<Q.C₁ := by linarith only [hSmall,Q.c₁_pos]
  obtain ⟨hMaps,_,hMono,hPoint,_,_⟩ :=
    actual_native_turn_cell_radial_gate D side hρ Q.c₁_pos hC hSmall
      hdlo hdhi hCap E M R bank tip i hLiteral
  have hA : A.support=Icc 0 W.length := (W.chart i).support
  let S := A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels
  let K := ({a,b}:Set ℝ) ∪ (Icc a b ∩ ((deriv y) ⁻¹' {0} ∪ y ⁻¹' Levels))
  have hK : K.Finite := actual_physical_turn_finite_parameter_event_marks CD side hρ hSmall hCap hLevels
  have hImage : rad '' S ⊆ K := by
    rintro _ ⟨s,hs,rfl⟩
    have hs' : s∈Icc 0 W.length := hA ▸ hs.1
    have hEq : A.point s = P (rad s) := hPoint s hs'
    refine Or.inr ⟨hMaps hs',Or.inr ?_⟩
    change (P (rad s)).im∈Levels
    rw [← hEq]
    exact hs.2
  have hInj : InjOn rad S := by
    intro u hu v hv he
    exact hMono.injOn (hA ▸ hu.1) (hA ▸ hv.1) he
  exact (hK.subset hImage).of_finite_image hInj

/-- Frame circles use their original one native child, not a
new angular enumeration. All finite levels pull back finitely on
that actual measured support. -/
theorem actual_native_circle_cell_finite_height_pullback
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (tip : Bool) (i : Fin 24) {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let p : D8StoppedContourIndex ι := Sum.inl (tip,Sum.inl i)
    ∀ c : Fin ((d8StoppedArcParents E M R) p).count,
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) ⟨p,c⟩
    (A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels).Finite := by
  intro p c A
  let EE := E tip
  let P := EE.cellPoint i
  let H := fun s : ℝ => (P s).im
  let J := Icc 0 (EE.cellLen i)
  let K := ({0,EE.cellLen i}:Set ℝ) ∪
    (J ∩ ((deriv H) ⁻¹' {0} ∪ H ⁻¹' (Levels ∪ ({EE.chart.tip.im-EE.ρ,EE.chart.tip.im+EE.ρ}:Set ℝ))))
  have hK : K.Finite := (actual_circle_native_finite_parameter_event_marks EE i hLevels).1
  have hA : A = EE.analyticSource (Sum.inl i) := rfl
  rw [hA]
  apply hK.subset
  intro s hs
  have hS := EE.analyticSource_support (Sum.inl i)
  have hs' : s∈EE.support (Sum.inl i) := hS ▸ hs.1
  refine Or.inr ⟨hs',Or.inr (Or.inl ?_)⟩
  change (P s).im∈Levels
  have hP := EE.analyticSource_point (Sum.inl i) hs'
  change (EE.analyticSource (Sum.inl i)).point s=P s at hP
  rw [← hP]
  exact hs.2

/-- A native source whose physical carrier is one graph over height
uses its own checked source injectivity to pull shared event levels
back. In particular this applies to the literal fixed-height middle
and parallel/ray graphs once their closed-source graph receipts
are inserted. -/
theorem actual_native_graph_cell_finite_height_pullback
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (x : ℝ→ℝ)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR j
    (∀ s∈A.support, (A.point s).re=x (A.point s).im) →
    (A.support ∩ (fun t => (A.point t).im) ⁻¹' Levels).Finite := by
  intro RR A hGraph
  let Y := fun s => (A.point s).im
  let S := A.support ∩ Y ⁻¹' Levels
  have hInj : InjOn Y S := by
    intro u hu v hv h
    apply (RR j.1).injective j.2 hu.1 hv.1
    exact Complex.ext ((hGraph u hu.1).trans ((congrArg x h).trans (hGraph v hv.1).symm)) h
  have hImage : Y '' S ⊆ Levels := by
    rintro _ ⟨u,hu,rfl⟩
    exact hu.2
  exact (hLevels.subset hImage).of_finite_image hInj


/-- Shared native height pullback with an actual finite collar fibre in
place of a false global graph requirement for the oblique collar. -/
theorem actual_stopped_native_finite_height_pullback_by_literal_collar
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let FinHit := fun j => ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun p : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M p).closedSource, z.re=x z.im
    (∀ bank tip i,
      FinHit ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ tip k, let C := (E tip).analyticSource (Sum.inr (some k))
      (C.support ∩ (fun t => (C.point t).im) ⁻¹' Levels).Finite) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    ∀ j, FinHit j := by
  intro RR A FinHit ParentGraph hTurn hCollar hParallel hMiddle j
  have hGraph (j : D8StoppedArcIndex E M R) (hj : ParentGraph j.1) : FinHit j := by
    obtain ⟨x,hx⟩ := hj
    apply actual_native_graph_cell_finite_height_pullback E M R j x hLevels
    intro s hs
    have hMem : (A j).point s∈(A j).closedSource := subset_closure (mem_image_of_mem _ hs)
    exact hx _ ((RR j.1).source_subset_parent j.2 hMem)
  rcases j with ⟨p,i⟩
  rcases p with ⟨tip,g⟩|⟨bank,g⟩
  · rcases g with k|k
    · exact actual_native_circle_cell_finite_height_pullback E M R tip k hLevels i
    · cases k with
      | some k => exact hCollar tip k
      | none =>
        apply actual_native_graph_cell_finite_height_pullback E M R
          ⟨Sum.inl (tip,Sum.inr none),i⟩ (fun _ => (E tip).chart.tip.re) hLevels
        intro s hs
        let id : CauchyLensEndpointPiece := Sum.inr none
        have hs' : s∈(E tip).support id :=
          (E tip).analyticSource_support id ▸ hs
        have he := (E tip).analyticSource_point id hs'
        change ((E tip).analyticSource id).point s=(E tip).outRay s at he
        change (((E tip).analyticSource id).point s).re=(E tip).chart.tip.re
        rw [he]
        cases tip <;> simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
          Complex.add_re,Complex.mul_re,Complex.mul_im]
  · rcases g with ⟨tip,isParallel⟩|k
    · cases isParallel
      · exact hTurn bank tip i
      · exact hGraph _ (hParallel bank tip)
    · exact hGraph _ (hMiddle bank k)


/-- Finite shared-height pullbacks on every unchanged D9 label.
Circle and vertical-ray selections use their actual frame source.
The turn/collar/parallel/middle inputs preserve their disjoint
native cases, rather than assuming injective heights on all lips. -/
theorem actual_stopped_native_finite_height_pullback_by_piece
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let FinHit := fun j => ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun p : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M p).closedSource, z.re=x z.im
    (∀ bank tip i,
      FinHit ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ tip k, ParentGraph (Sum.inl (tip,Sum.inr (some k)))) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    ∀ j, FinHit j := by
  intro RR A FinHit ParentGraph hTurn hCollar hParallel hMiddle
  apply actual_stopped_native_finite_height_pullback_by_literal_collar E M R hOut hLevels
    hTurn ?_ hParallel hMiddle
  intro tip k C
  let parent : D8StoppedContourIndex D8StoppedLipParent := Sum.inl (tip,Sum.inr (some k))
  let j : D8StoppedArcIndex E M R := ⟨parent,⟨0,by change 0 < 1; decide⟩⟩
  obtain ⟨x,hx⟩ := hCollar tip k
  change FinHit j
  apply actual_native_graph_cell_finite_height_pullback E M R j x hLevels
  intro s hs
  have hMem : (A j).point s∈(A j).closedSource := subset_closure (mem_image_of_mem _ hs)
  exact hx _ ((RR j.1).source_subset_parent j.2 hMem)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_cell_finite_height_pullback
#print axioms Nuttall.DeficitI.actual_native_circle_cell_finite_height_pullback
#print axioms Nuttall.DeficitI.actual_native_graph_cell_finite_height_pullback
#print axioms Nuttall.DeficitI.actual_stopped_native_finite_height_pullback_by_piece

#print axioms Nuttall.DeficitI.actual_stopped_native_finite_height_pullback_by_literal_collar
