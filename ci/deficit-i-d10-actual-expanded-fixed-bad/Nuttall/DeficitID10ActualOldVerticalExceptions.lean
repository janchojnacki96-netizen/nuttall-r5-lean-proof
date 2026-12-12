import Nuttall.DeficitIActualShortOriginalVerticalNativeContact
import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitID10NativeClosedInternalProbeAvoidance
import Mathlib.Analysis.Normed.Group.Bounded

/-! The two short old vertical segments are additional *target* exceptions.
They are not native operator indices or integration sources. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section
set_option autoImplicit false

def d8ActualShortOriginalVerticals (E : Bool → CauchyLensEndpointAssemblyData) : Set ℂ :=
  actualOriginalVerticalDiskPiece E false ∪ actualOriginalVerticalDiskPiece E true

theorem d8ActualShortOriginalVerticals_isCompact
    (E : Bool → CauchyLensEndpointAssemblyData) :
    IsCompact (d8ActualShortOriginalVerticals E) := by
  have h (tip : Bool) : IsCompact (actualOriginalVerticalDiskPiece E tip) := by
    unfold actualOriginalVerticalDiskPiece
    exact isCompact_Icc.image (continuous_const.add
      (continuous_const.mul Complex.continuous_ofReal))
  exact (h false).union (h true)

theorem d8ActualShortOriginalVerticals_eventually_real_exterior
    (E : Bool → CauchyLensEndpointAssemblyData) :
    ∀ᶠ x : ℝ in atTop, (x : ℂ) ∉ d8ActualShortOriginalVerticals E := by
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp
    (d8ActualShortOriginalVerticals_isCompact E).isBounded
  filter_upwards [eventually_gt_atTop (max 0 A)] with x hx
  have hx₀ : 0 < x := (le_max_left 0 A).trans_lt hx
  have hxA : A < x := (le_max_right 0 A).trans_lt hx
  intro h
  have hn := hA (x:ℂ) h
  rw [Complex.norm_of_nonneg hx₀.le] at hn
  exact hxA.not_ge hn

theorem d8ActualShortOriginalVerticals_native_contacts_finite
    (E : Bool → CauchyLensEndpointAssemblyData) (N : D10NativeParentFamily)
    (R : D8StoppedArcRefinement N)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier E N bank →
      (E tip).ρ≤‖z-(E tip).chart.tip‖)
    (i : D8StoppedArcIndex E N R) :
    ((d10StoppedSource E N R i).closedSource ∩ d8ActualShortOriginalVerticals E).Finite := by
  have hParent : (d10StoppedSource E N R i).closedSource ⊆
      (d8StoppedContourSource E N i.1).closedSource := by
    rcases i with ⟨j,k⟩
    rcases j with ⟨tip,p⟩|⟨bank,j⟩
    · change ((E tip).analyticSource p).closedSource ⊆ ((E tip).analyticSource p).closedSource
      exact fun _ hz => hz
    · change ((R bank j).cells.source k).closedSource ⊆ (N bank j).closedSource
      exact (R bank j).cells.source_subset_parent k
  have hOne (tip : Bool) :
      ((d10StoppedSource E N R i).closedSource ∩ actualOriginalVerticalDiskPiece E tip).Finite := by
    apply (Set.finite_singleton ((E tip).outRay 0)).subset
    intro z hz
    exact actual_parent_short_original_vertical_contact_is_attachment E N hFrames hRadius tip i.1
      ⟨hParent hz.1,hz.2⟩
  rw [d8ActualShortOriginalVerticals,inter_union_distrib_left]
  exact (hOne false).union (hOne true)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualShortOriginalVerticals_isCompact
#print axioms Nuttall.DeficitI.d8ActualShortOriginalVerticals_eventually_real_exterior
#print axioms Nuttall.DeficitI.d8ActualShortOriginalVerticals_native_contacts_finite
