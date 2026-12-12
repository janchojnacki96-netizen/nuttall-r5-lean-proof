import Nuttall.DeficitID10NativeBoundaryActualSignedTrimProbeFields
import Mathlib.Order.Interval.Set.OrdConnected

namespace Nuttall.DeficitI
open Set

/-- Every literal stopped source support is an interval. The original
frame pieces keep their exact bounded or ray support, and each
refined middle/radial cell uses its checked finite arclength chart. -/
theorem actual_stopped_source_support_ordConnected
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : D10NativeParentFamily) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) :
    Set.OrdConnected (d10StoppedSource E M R j).support := by
  rcases j with ⟨parent,i⟩
  cases parent with
  | inl parent =>
    rcases parent with ⟨tip,k⟩
    change Set.OrdConnected ((E tip).analyticSource k).support
    rw [(E tip).analyticSource_support]
    cases k with
    | inl c => exact Set.ordConnected_Icc
    | inr k =>
      cases k with
      | none => exact Set.ordConnected_Ioi
      | some j => exact Set.ordConnected_Icc
  | inr parent =>
    rcases parent with ⟨right,k⟩
    change Set.OrdConnected (((R right k).cells.source i).support)
    rw [((R right k).chart i).support]
    exact Set.ordConnected_Icc

/-- Once the exact selected inverse puts each trim endpoint on its
same literal support, the entire oriented integration interval
lies there. No Lebesgue-null difference or reparameterization is
needed to use W's true support. -/
theorem actual_stopped_source_trim_in_support
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : D10NativeParentFamily) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (x y : ℝ)
    (hx : x∈(d10StoppedSource E M R j).support)
    (hy : y∈(d10StoppedSource E M R j).support) :
    uIoc (min x y) (max x y) ⊆ (d10StoppedSource E M R j).support := by
  have h := (actual_stopped_source_support_ordConnected E M R j).uIcc_subset hx hy
  intro s hs
  have hh : s∈Icc (min x y) (max x y) := by
    simpa only [uIcc_of_le (min_le_max)] using (uIoc_subset_uIcc hs)
  exact h hh

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_source_support_ordConnected
#print axioms Nuttall.DeficitI.actual_stopped_source_trim_in_support
