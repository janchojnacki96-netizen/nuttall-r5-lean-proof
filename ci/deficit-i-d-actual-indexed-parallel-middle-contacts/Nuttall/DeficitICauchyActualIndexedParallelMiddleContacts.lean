import Nuttall.DeficitICauchyActualStoppedLipSources

/-! Exact contacts of each clipped parallel continuation parent with
the union of the same physical bank's three native middle parents.
This transports the existing signed-height stop theorem to the
actual labelwise source carriers. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

namespace Nuttall.DeficitI.D8StoppedLipLabelCarriers

variable {M : D8StoppedLipParent → CauchyAnalyticSource}
  {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
  {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}

/-- Recover the original single middle graph from the same three
indexed closed supports, not from an independently chosen graph. -/
theorem middle_closedSources_eq_graph
    (H : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁) :
    (⋃ i : Option Bool, (M (.inr i)).closedSource) =
      graphPoint (d8LipMiddleAbscissa rL u₀ gL c gU) '' Icc lL u₁ := by
  rw [G.image_union]
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    cases i with
    | none => exact Or.inl (Or.inr (H.centralMiddle ▸ hi))
    | some i =>
      cases i
      · exact Or.inl (Or.inl (H.lowerMiddle ▸ hi))
      · exact Or.inr (H.upperMiddle ▸ hi)
  · rintro ((hL|hC)|hU)
    · exact mem_iUnion_of_mem (some false) (H.lowerMiddle.symm ▸ hL)
    · exact mem_iUnion_of_mem none (H.centralMiddle.symm ▸ hC)
    · exact mem_iUnion_of_mem (some true) (H.upperMiddle.symm ▸ hU)

variable {q : Scales} {right : Bool}

theorem lowerParallel_closed_inter_middle
    (H : D8StoppedLipLabelCarriers M ZL ZU ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    {A : ℂ} {F F₁ F₂ Z₁ : ℂ → ℂ} (D : Chart q A F F₁ F₂ ZL Z₁ (-1))
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStop : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hSeam : ZL (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) stopL) = graphPoint gL lL) :
    (M (.inl (false,true))).closedSource ∩ (⋃ i : Option Bool, (M (.inr i)).closedSource) =
      {graphPoint gL lL} := by
  let f := d8LipMiddleAbscissa rL u₀ gL c gU
  have hfl : graphPoint f lL = graphPoint gL lL := by
    have he : f lL = gL lL := G.restrictions.1 ⟨le_rfl,G.lower_order⟩
    simp only [graphPoint,he]
  have hlU : lL ≤ u₁ := G.lower_order.trans (G.middle_order.le.trans G.upper_order)
  have hY : ∀ y ∈ Icc lL u₁, (-sideSign false)*lL ≤ (-sideSign false)*y := by
    intro y hy
    change -(-1 : ℝ)*lL ≤ -(-1 : ℝ)*y
    linarith only [hy.1]
  have H₀ := d8ActualParallel_clipped_inter_graph (tip := false) D hρ hSmall right hStop
    (show lL ∈ Icc lL u₁ from ⟨le_rfl,hlU⟩) hY (hSeam.trans hfl.symm)
  rw [H.lowerParallel,H.middle_closedSources_eq_graph G,← Set.image_comp]
  simpa only [Function.comp_apply,hfl] using H₀

theorem upperParallel_closed_inter_middle
    (H : D8StoppedLipLabelCarriers M ZL ZU ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    {A : ℂ} {F F₁ F₂ Z₁ : ℂ → ℂ} (D : Chart q A F F₁ F₂ ZU Z₁ 1)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStop : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hSeam : ZU (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) stopU) = graphPoint gU u₁) :
    (M (.inl (true,true))).closedSource ∩ (⋃ i : Option Bool, (M (.inr i)).closedSource) =
      {graphPoint gU u₁} := by
  let f := d8LipMiddleAbscissa rL u₀ gL c gU
  have hfu : graphPoint f u₁ = graphPoint gU u₁ := by
    have he : f u₁ = gU u₁ := G.restrictions.2.2 ⟨G.upper_order,le_rfl⟩
    simp only [graphPoint,he]
  have hlU : lL ≤ u₁ := G.lower_order.trans (G.middle_order.le.trans G.upper_order)
  have hY : ∀ y ∈ Icc lL u₁, (-sideSign true)*u₁ ≤ (-sideSign true)*y := by
    intro y hy
    change -(1 : ℝ)*u₁ ≤ -(1 : ℝ)*y
    linarith only [hy.2]
  have H₀ := d8ActualParallel_clipped_inter_graph (tip := true) D hρ hSmall right hStop
    (show u₁ ∈ Icc lL u₁ from ⟨hlU,le_rfl⟩) hY (hSeam.trans hfu.symm)
  rw [H.upperParallel,H.middle_closedSources_eq_graph G,← Set.image_comp]
  simpa only [Function.comp_apply,hfu] using H₀

end Nuttall.DeficitI.D8StoppedLipLabelCarriers
