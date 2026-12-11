import Nuttall.DeficitICauchyActualStoppedLipSources

/-! Exact same-bank incidences of the three real middle parents of the
labeled stopped contour. Adjacent native parents meet in one actual
seam; the separated lower/upper splice pair has no contact. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI.D8StoppedLipLabelCarriers

variable {M : D8StoppedLipParent → CauchyAnalyticSource}
  {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
  {gL c gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}

variable (H : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU
  gL c gU lL rL u₀ u₁) (G : D8LipMiddleData gL c gU lL rL u₀ u₁)

/-- The two actual seam points between the native lower splice,
central translate and native upper splice. -/
def middleSeamNodes (c : ℝ → ℝ) (rL u₀ : ℝ) : Set ℂ :=
  {graphPoint c rL, graphPoint c u₀}

theorem middleSeamNodes_finite (c : ℝ → ℝ) (rL u₀ : ℝ) :
    (middleSeamNodes c rL u₀).Finite :=
  (finite_singleton _).insert _

include H G

theorem lowerCentral_closed_inter :
    (M (.inr (some false))).closedSource ∩ (M (.inr none)).closedSource =
      {graphPoint c rL} := by
  rw [H.lowerMiddle,H.centralMiddle,
    d8GraphPoint_adjacent_images_inter G.lower_order G.middle_order.le G.lower_seam]
  simp only [graphPoint,G.lower_seam]

theorem centralUpper_closed_inter :
    (M (.inr none)).closedSource ∩ (M (.inr (some true))).closedSource =
      {graphPoint c u₀} := by
  rw [H.centralMiddle,H.upperMiddle,
    d8GraphPoint_adjacent_images_inter G.middle_order.le G.upper_order G.upper_seam.symm]

theorem lowerUpper_closed_disjoint :
    Disjoint (M (.inr (some false))).closedSource (M (.inr (some true))).closedSource := by
  rw [H.lowerMiddle,H.upperMiddle,Set.disjoint_left]
  rintro _ ⟨s,hs,hz⟩ ⟨t,ht,hw⟩
  have hst : s = t := by
    simpa [graphPoint,Complex.mul_im] using congrArg Complex.im (hz.trans hw.symm)
  have ht' : u₀ ≤ t := ht.1
  have hs' : s ≤ rL := hs.2
  linarith only [G.middle_order,hst,ht',hs']

theorem middle_closed_inter_subset_nodes {i j : Option Bool} (hij : i ≠ j) :
    (M (.inr i)).closedSource ∩ (M (.inr j)).closedSource ⊆ middleSeamNodes c rL u₀ := by
  have hL {z : ℂ} (hz : z ∈
      (M (.inr (some false))).closedSource ∩ (M (.inr none)).closedSource) :
      z ∈ middleSeamNodes c rL u₀ := by
    rw [H.lowerCentral_closed_inter G] at hz
    exact Or.inl hz
  have hU {z : ℂ} (hz : z ∈
      (M (.inr none)).closedSource ∩ (M (.inr (some true))).closedSource) :
      z ∈ middleSeamNodes c rL u₀ := by
    rw [H.centralUpper_closed_inter G] at hz
    exact Or.inr hz
  have hLU := Set.disjoint_left.mp (H.lowerUpper_closed_disjoint G)
  intro z hz
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      cases j
      · exact hL ⟨hz.2,hz.1⟩
      · exact hU hz
  | some i =>
    cases j with
    | none =>
      cases i
      · exact hL hz
      · exact hU ⟨hz.2,hz.1⟩
    | some j =>
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact (hLU hz.1 hz.2).elim
      · exact (hLU hz.2 hz.1).elim
      · exact (hij rfl).elim

end Nuttall.DeficitI.D8StoppedLipLabelCarriers
