import Nuttall.DeficitIActualBoundedNativeSourceHeightBandRows
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section

/-- The true physical chart of a native short cell already carries
both ordinary arclength jets, including at its compact endpoints.
Do not differentiate the padded point/tangent fields; transfer the
curve/tangent identities on the unchanged native support. -/
theorem actual_native_short_cell_height_band_rows
    {A : CauchyAnalyticSource} {P V : ℝ→ℂ} {κ ℓ lo hi anchor : ℝ}
    (W : CauchyArcData P V κ ℓ)
    (hSupp : A.support=Icc 0 ℓ)
    (hP : EqOn A.point P A.support) (hV : EqOn A.tangent V A.support)
    (hInj : InjOn A.point A.support)
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let h := fun t : ℝ => (P t).im
    (Icc 0 ℓ ∩ h ⁻¹' H).Finite →
    h 0∈H → h ℓ∈H →
    (∀ t∈Ioo 0 ℓ, (V t).im=0→h t∈H) →
    Nonempty (D8HeightBandArcRows A.closedSource lo hi) := by
  intro h hF h0 h1 hStat
  obtain ⟨acc,hAcc,_⟩ := W.tangentDeriv
  have hP' : EqOn P A.point (Icc 0 ℓ) := by
    intro t ht
    exact (hP (hSupp.symm ▸ ht)).symm
  have hV' : EqOn V A.tangent (Icc 0 ℓ) := by
    intro t ht
    exact (hV (hSupp.symm ▸ ht)).symm
  apply actual_bounded_native_source_height_band_rows A W.length_nonneg hSupp hInj
    P V acc hP' hV' W.curveDeriv (fun t ht => hAcc t (Ioo_subset_Icc_self ht))
    hAnchor hGap hF h0 h1
  intro t ht ht₀
  rw [←hV' (Ioo_subset_Icc_self ht)] at ht₀
  exact hStat t ht ht₀

/-- All refined continuation cells (turn, parallel, either splice,
central) use the same existing cell chart and same native parameter
interval. The full ordinary geometric jet is obtained here uniformly
for those four actual families. -/
theorem actual_refined_native_height_band_rows
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (i : Fin W.cells.count)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let h := fun s : ℝ => (W.parentPoint (W.start i+s)).im
    (Icc 0 W.length ∩ h ⁻¹' H).Finite →
    h 0∈H → h W.length∈H →
    (∀ s∈Ioo 0 W.length, (W.parentTangent (W.start i+s)).im=0→h s∈H) →
    Nonempty (D8HeightBandArcRows (W.cells.source i).closedSource lo hi) := by
  intro h hF h0 h1 hStat
  let C := W.chart i
  exact actual_native_short_cell_height_band_rows C.shortData C.support C.point C.tangent
    (W.cells.injective i) hAnchor hGap hF h0 h1 hStat

/-- Old oblique collar in the unmodified 27-piece endpoint frame:
native support, first and second arclength jets all come from its
actual short-angle certificate on the same chart. -/
theorem actual_native_endpoint_collar_height_band_rows
    (E : CauchyLensEndpointAssemblyData) (k : Bool) {lo hi anchor : ℝ}
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let idx : CauchyLensEndpointPiece := Sum.inr (some k)
    let C := E.collar k
    let h := fun s : ℝ => (C.point s).im
    (Icc 0 C.len ∩ h ⁻¹' H).Finite →
    h 0∈H → h C.len∈H →
    (∀ s∈Ioo 0 C.len, (C.velocity s).im=0→h s∈H) →
    Nonempty (D8HeightBandArcRows (E.analyticSource idx).closedSource lo hi) := by
  intro idx C h hF h0 h1 hStat
  let A := E.analyticSource idx
  have hSupp : A.support=Icc 0 C.len := E.analyticSource_support idx
  have hP : EqOn A.point C.point A.support := by
    rw [hSupp]
    exact E.analyticSource_point idx
  have hV : EqOn A.tangent C.velocity A.support := by
    rw [hSupp]
    exact E.analyticSource_tangent idx
  exact actual_native_short_cell_height_band_rows (C.shortData (E.short k)) hSupp hP hV
    (E.analyticSource_injOn_support idx) hAnchor hGap hF h0 h1 hStat

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_short_cell_height_band_rows
#print axioms Nuttall.DeficitI.actual_refined_native_height_band_rows
#print axioms Nuttall.DeficitI.actual_native_endpoint_collar_height_band_rows
