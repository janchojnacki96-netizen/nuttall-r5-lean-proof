import Nuttall.DeficitICauchyLensEndpointCarrier
import Mathlib.Data.Set.Finite.Lattice

/-! The actual local 27-source frame has a finite geometric exception
set: all closed-source pair contacts are native endpoint nodes. This
uses the existing interior-anchor exclusion of the same frame. It
does not assert exclusions against pieces of the other endpoint or
against the continued lens. -/

noncomputable section

open Set

namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

variable (E : CauchyLensEndpointAssemblyData)

/-- Only the true endpoints of the closed native supports, including
the finite attachment point of the outward ray. -/
def endpointSourceNodes : CauchyLensEndpointPiece → Set ℂ
  | .inl i => {E.cellPoint i 0, E.cellPoint i (E.cellLen i)}
  | .inr none => {E.outRay 0}
  | .inr (some j) => {(E.collar j).point 0, (E.collar j).point (E.collar j).len}

def endpointFrameNodes : Set ℂ := ⋃ i, E.endpointSourceNodes i

theorem endpointSourceNodes_finite (i : CauchyLensEndpointPiece) :
    (E.endpointSourceNodes i).Finite := by
  rcases i with i|i
  · exact (finite_singleton _).insert _
  · cases i with
    | none => exact finite_singleton _
    | some j => exact (finite_singleton _).insert _

theorem endpointFrameNodes_finite : E.endpointFrameNodes.Finite := by
  classical
  exact Set.finite_iUnion E.endpointSourceNodes_finite

private theorem nativeCell_closedSource (i : Fin 24) :
    (E.analyticSource (.inl i)).closedSource = E.cellPoint i '' Icc 0 (E.cellLen i) := by
  rw [E.analyticSource_closedSource]
  exact (isCompact_Icc.image_of_continuousOn (E.cellFinite i).continuousOn).isClosed.closure_eq

private theorem nativeCollar_closedSource (j : Bool) :
    (E.analyticSource (.inr (some j))).closedSource =
      (E.collar j).point '' Icc 0 (E.collar j).len := by
  rw [E.analyticSource_closedSource]
  exact (isCompact_Icc.image_of_continuousOn (E.collar j).finiteData.continuousOn).isClosed.closure_eq

private theorem pair_mem_of_not_mem_Ioo {p : ℝ → ℂ} {L s : ℝ}
    (hs : s ∈ Icc 0 L) (h : s ∉ Ioo 0 L) :
    p s ∈ ({p 0, p L} : Set ℂ) := by
  by_cases h0 : s = 0
  · simp [h0]
  by_cases hL : s = L
  · simp [hL]
  exact (h ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 hL⟩).elim

theorem closedSources_inter_subset_sourceNodes {i j : CauchyLensEndpointPiece} (hij : i ≠ j) :
    (E.analyticSource i).closedSource ∩ (E.analyticSource j).closedSource ⊆
      E.endpointSourceNodes i := by
  have havoid {s : ℝ} (hs : s ∈ E.interior i) :
      E.point i s ∉ (E.analyticSource j).closedSource := by
    have H := E.analyticSource_offdiag_anchor hij hs
    rwa [E.analyticSource_point i (E.interior_subset i hs)] at H
  intro z hz
  rcases hz with ⟨hi,hj⟩
  rcases i with k|k
  · rw [E.nativeCell_closedSource k] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    exact pair_mem_of_not_mem_Ioo hs (fun h => havoid h hj)
  · cases k with
    | none =>
      rw [E.ray_closedSource] at hi
      obtain ⟨s,hs,rfl⟩ := hi
      have hs' : 0 ≤ s := hs
      by_cases h0 : s = 0
      · simp [endpointSourceNodes,h0]
      exact (havoid (lt_of_le_of_ne hs' (Ne.symm h0)) hj).elim
    | some k =>
      rw [E.nativeCollar_closedSource k] at hi
      obtain ⟨s,hs,rfl⟩ := hi
      exact pair_mem_of_not_mem_Ioo hs (fun h => havoid h hj)

/-- Both native members of a distinct local pair meet only in the
finite exception set of the same physical endpoint frame. -/
theorem closedSources_inter_subset_frameNodes {i j : CauchyLensEndpointPiece} (hij : i ≠ j) :
    (E.analyticSource i).closedSource ∩ (E.analyticSource j).closedSource ⊆ E.endpointFrameNodes :=
  fun _ hz => mem_iUnion_of_mem i (E.closedSources_inter_subset_sourceNodes hij hz)

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData
