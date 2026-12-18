import Nuttall.DeficitIActualStoppedHAugmentedCarrier
import Nuttall.DeficitICauchyActualInternalSectorContactTransfer

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Every actual native parent stays outside both open endpoint
disks. Hence it can meet a short original vertical piece only at
its genuine circle/ray attachment, already scheduled as an event
height. The native outward ray is not an extra artificial edge. -/
theorem actual_parent_short_original_vertical_contact_is_attachment
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hBank : ∀ bank tip z, z∈(d8StoppedCollarCarrier E false bank ∪
      d8StoppedCollarCarrier E true bank) ∪ (⋃ j, (M bank j).closedSource) →
      (E tip).ρ ≤ ‖z-(E tip).chart.tip‖)
    (tip : Bool) (i : D8StoppedContourIndex D8StoppedLipParent) :
    ((d8StoppedContourSource E M i).closedSource ∩ actualOriginalVerticalDiskPiece E tip) ⊆
      {(E tip).outRay 0} := by
  rintro z ⟨hz,⟨t,ht,rfl⟩⟩
  let z := (E tip).chart.tip+(E tip).o*(t:ℂ)
  change z∈(d8StoppedContourSource E M i).closedSource at hz
  have hR : ‖z-(E tip).chart.tip‖=t := by
    simp only [z,add_sub_cancel_left,Complex.norm_mul,(E tip).o_unit,one_mul,
      Complex.norm_of_nonneg ht.1]
  have hE : (E tip).ρ ≤ t := by
    rcases i with ⟨T,part⟩|⟨bank,j⟩
    · change z∈((E T).analyticSource part).closedSource at hz
      by_cases he : T=tip
      · subst T
        rw [←hR]
        exact (E tip).nativeFrame_radius_lower part hz
      · have hOpp : tip=(!T) := by cases tip <;> cases T <;> simp_all
        have hBall : z∈closedBall (E tip).chart.tip (E tip).ρ := by
          rw [mem_closedBall,dist_eq_norm,hR]
          exact ht.2
        have hD := d8NativeFrame_oppositeClosedDisk_disjoint E hFrames T part
        rw [←hOpp] at hD
        exact (Set.disjoint_left.mp hD hz hBall).elim
    · change z∈(M bank j).closedSource at hz
      rw [←hR]
      exact hBank bank tip z (Or.inr (mem_iUnion_of_mem j hz))
  have ht' : t=(E tip).ρ := le_antisymm ht.2 hE
  apply mem_singleton_iff.mpr
  change z=(E tip).outRay 0
  simp only [z,ht',CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,add_zero]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_parent_short_original_vertical_contact_is_attachment
