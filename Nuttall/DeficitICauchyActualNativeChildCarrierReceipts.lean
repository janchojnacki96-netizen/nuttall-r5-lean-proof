import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICauchyPhysicalNativeRefinement

/-! Exact closed-image supports of the literal selected native
children. Membership is inherited from the checked actual parent;
the parallel model is rewritten to the full transition only on
its own allowed radius interval. -/

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensHorizontalOverlap

noncomputable section

namespace Nuttall.DeficitI.D8StoppedLipLabelCarriers

variable {M : D8StoppedLipParent → CauchyAnalyticSource}
  {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ}
  {jL jU : Bool} {gL gC gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
  (H : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU
    gL gC gU lL rL u₀ u₁) (R : ∀ i, CauchyPhysicalNativeCells (M i))

include H

theorem nativeLetterSupports :
    let d := C₁*ρ
    (∀ i : Fin (R (.inl (false,false))).count,
      ((R (.inl (false,false))).source i).closedSource ⊆
        ZL '' (lensTransition ρ c₁ C₁ jL '' Icc d (2*d))) ∧
    (∀ i : Fin (R (.inl (true,false))).count,
      ((R (.inl (true,false))).source i).closedSource ⊆
        ZU '' (lensTransition ρ c₁ C₁ jU '' Icc d (2*d))) ∧
    (∀ i : Fin (R (.inl (false,true))).count,
      ((R (.inl (false,true))).source i).closedSource ⊆
        (ZL ∘ lensHorizontal (c₁*ρ) jL) '' Icc (2*d) stopL) ∧
    (∀ i : Fin (R (.inl (true,true))).count,
      ((R (.inl (true,true))).source i).closedSource ⊆
        (ZU ∘ lensHorizontal (c₁*ρ) jU) '' Icc (2*d) stopU) ∧
    (∀ i : Fin (R (.inr (some false))).count,
      ((R (.inr (some false))).source i).closedSource ⊆ graphPoint gL '' Icc lL rL) ∧
    (∀ i : Fin (R (.inr none)).count,
      ((R (.inr none)).source i).closedSource ⊆ graphPoint gC '' Icc rL u₀) ∧
    (∀ i : Fin (R (.inr (some true))).count,
      ((R (.inr (some true))).source i).closedSource ⊆ graphPoint gU '' Icc u₀ u₁) := by
  intro d
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact ((R (.inl (false,false))).source_subset_parent i).trans (le_of_eq H.lowerTurn)
  · intro i
    exact ((R (.inl (true,false))).source_subset_parent i).trans (le_of_eq H.upperTurn)
  · intro i
    refine ((R (.inl (false,true))).source_subset_parent i).trans ?_
    rw [H.lowerParallel,Set.image_comp]
  · intro i
    refine ((R (.inl (true,true))).source_subset_parent i).trans ?_
    rw [H.upperParallel,Set.image_comp]
  · intro i
    exact ((R (.inr (some false))).source_subset_parent i).trans (le_of_eq H.lowerMiddle)
  · intro i
    exact ((R (.inr none)).source_subset_parent i).trans (le_of_eq H.centralMiddle)
  · intro i
    exact ((R (.inr (some true))).source_subset_parent i).trans (le_of_eq H.upperMiddle)

set_option maxHeartbeats 800000 in
theorem nativeAddedTransitionSupports
    {S : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hTurn : 2*(C₁*ρ) ≤ S) (hSL : stopL ≤ S) (hSU : stopU ≤ S) :
    let d := C₁*ρ
    (∀ par : Bool, ∀ i : Fin (R (.inl (false,par))).count,
      ((R (.inl (false,par))).source i).closedSource ⊆
        (ZL ∘ lensTransition ρ c₁ C₁ jL) '' Icc d S) ∧
    (∀ par : Bool, ∀ i : Fin (R (.inl (true,par))).count,
      ((R (.inl (true,par))).source i).closedSource ⊆
        (ZU ∘ lensTransition ρ c₁ C₁ jU) '' Icc d S) := by
  intro d
  obtain ⟨hLT,hUT,hLP,hUP,_,_,_⟩ := H.nativeLetterSupports R
  have hStart : d ≤ 2*d := by
    have hd : 0 ≤ d := mul_nonneg hC.le hρ.le
    linarith only [hd]
  have hT (Z : ℂ → ℂ) (j : Bool) :
      Z '' (lensTransition ρ c₁ C₁ j '' Icc d (2*d)) ⊆
        (Z ∘ lensTransition ρ c₁ C₁ j) '' Icc d S := by
    rw [← Set.image_comp]
    exact Set.image_mono (Icc_subset_Icc_right hTurn)
  have hP (Z : ℂ → ℂ) (j : Bool) {stop : ℝ} (hStop : stop ≤ S) :
      (Z ∘ lensHorizontal (c₁*ρ) j) '' Icc (2*d) stop ⊆
        (Z ∘ lensTransition ρ c₁ C₁ j) '' Icc d S := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨t,⟨hStart.trans ht.1,ht.2.trans hStop⟩,?_⟩
    exact congrArg Z (lensTransition_right_value_D ρ c₁ C₁ t j hρ hc hC hSmall ht.1).1
  constructor
  · intro par i
    cases par
    · exact (hLT i).trans (hT ZL jL)
    · exact (hLP i).trans (hP ZL jL hSL)
  · intro par i
    cases par
    · exact (hUT i).trans (hT ZU jU)
    · exact (hUP i).trans (hP ZU jU hSU)

end Nuttall.DeficitI.D8StoppedLipLabelCarriers
