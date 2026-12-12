import Nuttall.DeficitICauchyActualIndexedParallelMiddleContacts

/-! Exact equality between an actual labeled native bank (including
both old collars from the endpoint frames) and the model/height lip
used for cross-bank and circle-contact proofs. The start and stop
remain those of the native collar and actual parallel prefix. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

theorem d8StoppedCollarCarrier_eq_radial_image
    (E : Bool → CauchyLensEndpointAssemblyData) (tip right : Bool)
    {Z : ℂ → ℂ} {d : ℝ}
    (hZ : (E tip).chart.Z = Z)
    (hStop : ((E tip).collar (endpointLensUpper tip right)).stop = d) :
    d8StoppedCollarCarrier E tip right =
      Z '' (lensRay (endpointLensUpper tip right) ''
        Icc ((E tip).collar (endpointLensUpper tip right)).start d) := by
  change (E tip).chart.point (endpointLensUpper tip right) ''
      Icc ((E tip).collar (endpointLensUpper tip right)).start
        ((E tip).collar (endpointLensUpper tip right)).stop = _
  rw [hStop,← Set.image_comp]
  apply Set.image_congr
  intro t ht
  change (E tip).chart.Z (cauchyAiryLensDirection (endpointLensUpper tip right)*(t:ℂ)) =
    Z (lensRay (endpointLensUpper tip right) t)
  rw [hZ,d8AiryModelRay_eq]

namespace D8StoppedLipLabelCarriers

theorem physical_lip_union_eq_model_middle
    {M : D8StoppedLipParent → CauchyAnalyticSource}
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {right : Bool}
    {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (H : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (E : Bool → CauchyLensEndpointAssemblyData)
    (hZL : (E false).chart.Z = ZL) (hZU : (E true).chart.Z = ZU)
    (hStopL : ((E false).collar (endpointLensUpper false right)).stop = C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true right)).stop = C₁*ρ) :
    let jL := endpointLensUpper false right
    let jU := endpointLensUpper true right
    let startL := ((E false).collar jL).start
    let startU := ((E true).collar jU).start
    ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
      ⋃ j, (M j).closedSource) =
      ((ZL '' modelSupport ρ c₁ C₁ startL stopL jL) ∪
        (ZU '' modelSupport ρ c₁ C₁ startU stopU jU)) ∪
        (graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) '' Icc lL u₁) := by
  intro jL jU startL startU
  let SL := d8StoppedCollarCarrier E false right
  let SU := d8StoppedCollarCarrier E true right
  let TL := (M (.inl (false,false))).closedSource
  let PL := (M (.inl (false,true))).closedSource
  let TU := (M (.inl (true,false))).closedSource
  let PU := (M (.inl (true,true))).closedSource
  let J := ⋃ j : Option Bool, (M (.inr j)).closedSource
  have hL : (SL ∪ TL) ∪ PL = ZL '' modelSupport ρ c₁ C₁ startL stopL jL := by
    change ((d8StoppedCollarCarrier E false right ∪ (M (.inl (false,false))).closedSource) ∪
      (M (.inl (false,true))).closedSource) = _
    rw [d8StoppedCollarCarrier_eq_radial_image E false right hZL hStopL,
      H.lowerTurn,H.lowerParallel,modelSupport,Set.image_union,Set.image_union]
  have hU : (SU ∪ TU) ∪ PU = ZU '' modelSupport ρ c₁ C₁ startU stopU jU := by
    change ((d8StoppedCollarCarrier E true right ∪ (M (.inl (true,false))).closedSource) ∪
      (M (.inl (true,true))).closedSource) = _
    rw [d8StoppedCollarCarrier_eq_radial_image E true right hZU hStopU,
      H.upperTurn,H.upperParallel,modelSupport,Set.image_union,Set.image_union]
  have hJ : J = graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) '' Icc lL u₁ :=
    H.middle_closedSources_eq_graph G
  have hM : (⋃ j, (M j).closedSource) = ((TL ∪ PL) ∪ (TU ∪ PU)) ∪ J := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      rcases j with ⟨tip,r⟩|j
      · cases tip <;> cases r
        · exact Or.inl (Or.inl (Or.inl hj))
        · exact Or.inl (Or.inl (Or.inr hj))
        · exact Or.inl (Or.inr (Or.inl hj))
        · exact Or.inl (Or.inr (Or.inr hj))
      · exact Or.inr (mem_iUnion_of_mem j hj)
    · rintro (((h|h)|(h|h))|h)
      · exact mem_iUnion_of_mem (.inl (false,false)) h
      · exact mem_iUnion_of_mem (.inl (false,true)) h
      · exact mem_iUnion_of_mem (.inl (true,false)) h
      · exact mem_iUnion_of_mem (.inl (true,true)) h
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact mem_iUnion_of_mem (.inr j) hj
  rw [hM,←hL,←hU,←hJ]
  change (SL ∪ SU) ∪ (((TL ∪ PL) ∪ (TU ∪ PU)) ∪ J) =
    (((SL ∪ TL) ∪ PL) ∪ ((SU ∪ TU) ∪ PU)) ∪ J
  ext z
  simp only [Set.mem_union]
  tauto

end D8StoppedLipLabelCarriers
end Nuttall.DeficitI
