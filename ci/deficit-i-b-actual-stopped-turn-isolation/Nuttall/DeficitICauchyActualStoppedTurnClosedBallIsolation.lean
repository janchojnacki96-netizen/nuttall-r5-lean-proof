import Nuttall.DeficitICauchyActualStoppedLipRefinements

namespace Nuttall.DeficitI
open Complex Set Metric Filter
open scoped Topology
noncomputable section

/-- Compact-neighborhood version of the finite closed-source
isolation argument; unbounded stopped rays need only be closed. -/
private theorem closedBall_isolates_finite_native_sources
    {ι : Type*} [Finite ι] (A : ι→CauchyAnalyticSource) (i : ι)
    {z₀ : ℂ} {K : Set ℂ} (hK : IsClosed K) (hzK : z₀∉K)
    (hOther : ∀ j, j≠i → z₀∉(A j).closedSource) :
    ∃ δ>0, (closedBall z₀ δ ∩ K = ∅) ∧
      ∀ z∈closedBall z₀ δ, (z∈⋃ j, (A j).closedSource) ↔ z∈(A i).closedSource := by
  let F := ⋃ j : {j : ι // j≠i}, (A j.val).closedSource
  have hF : IsClosed F := isClosed_iUnion_of_finite fun j => (A j.val).isClosed_closedSource
  have hOff : z₀∉F ∪ K := by
    rintro (hz | hz)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      exact hOther j.val j.property hj
    · exact hzK hz
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp ((hF.union hK).isOpen_compl.mem_nhds hOff)
  have hδ : 0<r/2 := by positivity
  have hCB : closedBall z₀ (r/2) ⊆ (F ∪ K)ᶜ := by
    intro z hz
    exact hBall (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))
  refine ⟨r/2,hδ,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hCB hz.1 (Or.inr hz.2)
  · intro z hz
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases e : j=i
      · subst j
        exact hj
      · exact False.elim (hCB hz (Or.inl (mem_iUnion_of_mem ⟨j,e⟩ hj)))
    · exact fun h => mem_iUnion_of_mem i h

/-- Isolate the actual stopped radial turn's parent. Internal
subdivision nodes of that same turn are allowed, since all its
cells are retained together. Other native parents, including all
stopped rays, are absent throughout one compact neighborhood. K
can include the original cut, endpoint disks and the evaluation
point when these are closed and known not to contain the turn. -/
theorem actual_stopped_turn_parent_isolated_closedBall
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (R : ∀ right j, CauchyPhysicalNativeCells (M right j))
    {N K : Set ℂ}
    (hParent : ∀ i j, i≠j →
      (d8StoppedContourSource E M i).closedSource ∩ (d8StoppedContourSource E M j).closedSource ⊆ N)
    (right tip : Bool) {z₀ : ℂ}
    (hz : z₀∈(M right (.inl (tip,false))).closedSource)
    (hzN : z₀∉N) (hK : IsClosed K) (hzK : z₀∉K) :
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    ∃ δ>0, (closedBall z₀ δ ∩ K = ∅) ∧
      ∀ z∈closedBall z₀ δ, (z∈⋃ i, (A i).closedSource) ↔
        z∈(M right (.inl (tip,false))).closedSource := by
  intro RR A
  let i : D8StoppedContourIndex D8StoppedLipParent := .inr (right,.inl (tip,false))
  have hi : z₀∈(d8StoppedContourSource E M i).closedSource := hz
  have hOther (j : D8StoppedContourIndex D8StoppedLipParent) (hji : j≠i) :
      z₀∉(d8StoppedContourSource E M j).closedSource :=
    fun hj => hzN (hParent i j (Ne.symm hji) ⟨hi,hj⟩)
  obtain ⟨δ,hδ,hClear,hIso⟩ := closedBall_isolates_finite_native_sources
    (d8StoppedContourSource E M) i hK hzK hOther
  refine ⟨δ,hδ,hClear,?_⟩
  intro z hz
  have hC : (⋃ i, (A i).closedSource) = ⋃ j, (d8StoppedContourSource E M j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier RR
  rw [hC]
  exact hIso z hz

/-- When the turn point also avoids native subdivision contacts,
one specific genuine arclength cell suffices. This stronger
single-cell statement must not be used at its shared endpoints. -/
theorem actual_stopped_turn_cell_isolated_closedBall
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (R : ∀ right j, CauchyPhysicalNativeCells (M right j))
    {N K : Set ℂ}
    (hParent : ∀ i j, i≠j →
      (d8StoppedContourSource E M i).closedSource ∩ (d8StoppedContourSource E M j).closedSource ⊆ N)
    (right tip : Bool) (k : Fin (R right (.inl (tip,false))).count) {z₀ : ℂ}
    (hK : IsClosed K) (hzK : z₀∉K) :
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let i : CauchyPhysicalNativeCells.Index RR := ⟨.inr (right,.inl (tip,false)),k⟩
    z₀∈(A i).closedSource → z₀∉CauchyPhysicalNativeCells.contactNodes RR N →
    ∃ δ>0, (closedBall z₀ δ ∩ K = ∅) ∧
      ∀ z∈closedBall z₀ δ, (z∈⋃ j, (A j).closedSource) ↔ z∈(A i).closedSource := by
  intro RR A i hi hzN
  have hOther (j : CauchyPhysicalNativeCells.Index RR) (hji : j≠i) : z₀∉(A j).closedSource :=
    fun hj => hzN (CauchyPhysicalNativeCells.physicalSources_inter_subset_nodes
      RR hParent (Ne.symm hji) ⟨hi,hj⟩)
  exact closedBall_isolates_finite_native_sources A i hK hzK hOther

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_turn_parent_isolated_closedBall
#print axioms Nuttall.DeficitI.actual_stopped_turn_cell_isolated_closedBall
