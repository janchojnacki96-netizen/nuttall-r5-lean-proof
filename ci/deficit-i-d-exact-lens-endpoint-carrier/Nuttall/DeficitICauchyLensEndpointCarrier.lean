import Nuttall.DeficitICauchyLensEndpointOffContour
import Mathlib.Topology.Order.DenselyOrdered

/-! The exact closed geometric carriers of the 27 endpoint blocks.
The padding in parameter space creates no physical pieces. -/

noncomputable section

open Complex Set Metric

namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

variable (E : CauchyLensEndpointAssemblyData)

/-- The closed images of the native arclength cells cover precisely
the actual circle. Half-open angular coverage suffices for inclusion
of every physical point; closing the cells adds no other points. -/
theorem circle_closedSources :
    (⋃ i : Fin 24, (E.analyticSource (.inl i)).closedSource) =
      {z : ℂ | ‖z-E.chart.tip‖ = E.ρ} := by
  let S : Set ℂ := {z : ℂ | ‖z-E.chart.tip‖ = E.ρ}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact (continuous_id.sub continuous_const).norm
    · exact continuous_const
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [E.analyticSource_closedSource] at hi
    have hSub : E.point (.inl i) '' E.support (.inl i) ⊆ S := by
      rintro _ ⟨s,_,rfl⟩
      change ‖E.cellPoint i s-E.chart.tip‖ = E.ρ
      rw [cellPoint,cauchyLensCircleCellPatch_angular]
      exact cauchyCirclePoint_norm_sub_center E.o_unit E.ρ_pos.le _ _
    exact closure_minimal hSub hS hi
  · intro hz
    rw [← E.angles.physical_cells_cover E.o_unit E.ρ_pos.le] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [← cauchyLensCircleCellPatch_image E.ρ_pos i] at hi
    obtain ⟨s,hs,hEq⟩ := hi
    have hs' : s ∈ E.support (.inl i) := ⟨hs.1,hs.2.le⟩
    refine mem_iUnion_of_mem i ?_
    rw [E.analyticSource_closedSource]
    exact subset_closure ⟨s,hs',hEq⟩

/-- The open arclength support on a ray has the exact closed physical
ray as its carrier. This includes the circle attachment, but adds no
extra measure or line on the inward half. -/
theorem ray_closedSource :
    (E.analyticSource (.inr none)).closedSource = E.outRay '' Ici (0 : ℝ) := by
  rw [E.analyticSource_closedSource]
  change closure (E.outRay '' Ioi (0 : ℝ)) = _
  have hIso : Isometry E.outRay := by
    apply Isometry.of_dist_eq
    intro s t
    have hsub : E.outRay s-E.outRay t = ((s-t : ℝ) : ℂ)*E.o :=
      cauchyCircleOutRay_sub E.chart.tip E.o E.ρ t s
    rw [dist_eq_norm,Real.dist_eq,hsub,norm_mul,E.o_unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [hIso.isClosedEmbedding.closure_image_eq,closure_Ioi]

/-- The collar keeps its very same chart ray and true exit-to-stop
radial interval after native arclength transport. -/
theorem collar_closedSource (j : Bool) :
    (E.analyticSource (.inr (some j))).closedSource =
      E.chart.point j '' Icc (E.collar j).start (E.collar j).stop := by
  rw [E.analyticSource_closedSource]
  change closure ((E.collar j).point '' Icc 0 (E.collar j).len) = _
  rw [(isCompact_Icc.image_of_continuousOn (E.collar j).finiteData.continuousOn).isClosed.closure_eq,
    (E.collar j).arclength_cover,E.side j]

/-- The literal endpoint frame contains the circle, outgoing ray and
the two true Airy collars, counted exactly once as source labels.
The equality is of geometric sets and does not identify labels or
multiply the measures at their common nodes. -/
theorem closedCarrier_eq :
    (⋃ i, (E.analyticSource i).closedSource) =
      ({z : ℂ | ‖z-E.chart.tip‖ = E.ρ} ∪ (E.outRay '' Ici (0 : ℝ))) ∪
        (⋃ j : Bool, E.chart.point j '' Icc (E.collar j).start (E.collar j).stop) := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rcases i with i|i
    · have hc : z ∈ ⋃ j : Fin 24, (E.analyticSource (.inl j)).closedSource := mem_iUnion_of_mem i hi
      rw [E.circle_closedSources] at hc
      exact Or.inl (Or.inl hc)
    · cases i with
      | none =>
          rw [E.ray_closedSource] at hi
          exact Or.inl (Or.inr hi)
      | some j =>
          rw [E.collar_closedSource j] at hi
          exact Or.inr (mem_iUnion_of_mem j hi)
  · rintro ((hc|hr)|hf)
    · rw [← E.circle_closedSources] at hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      exact mem_iUnion_of_mem (.inl i) hi
    · refine mem_iUnion_of_mem (.inr none) ?_
      rwa [E.ray_closedSource]
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hf
      refine mem_iUnion_of_mem (.inr (some j)) ?_
      rwa [E.collar_closedSource j]

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData
