import Nuttall.DeficitIActualBoundedNativeSourceHeightBandRows
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

/-! Keep the inverse branch of an actual short native row together with
its graph jets. The height comparison below uses the literal source
point on native support, not a separately selected graph or parameter. -/
namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- Receipt of the exact parameter fragment behind each selected
native graph row. No integral sign or bank value is a field. -/
def D8NativeHeightBandFragments (A : CauchyAnalyticSource) (H : Set ℝ)
    {lo hi : ℝ} (rows : D8HeightBandArcRows A.closedSource lo hi) : Prop :=
  let y := fun s : ℝ => (A.point s).im
  ∀ i : Fin rows.count, ∃ (l r : ℝ) (inv : ℝ → ℝ),
    Icc l r ⊆ A.support ∧ l < r ∧ y l∈H ∧ y r∈H ∧
    Disjoint (Ioo l r) (y ⁻¹' H) ∧
    (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) ∧
    ∀ v∈Ioo lo hi,
      inv v∈Ioo l r ∧ y (inv v)=v ∧
      A.point (inv v)=cartPoint (rows.X i v) v ∧
      rows.X₁ i v=(A.tangent (inv v)).re/(A.tangent (inv v)).im ∧
      (A.tangent (inv v)).im≠0 ∧
      HasDerivAt inv ((A.tangent (inv v)).im)⁻¹ v

set_option maxHeartbeats 1800000 in
theorem actual_native_short_cell_height_band_rows_with_fragments
    {A : CauchyAnalyticSource} {P V : ℝ → ℂ} {κ ℓ lo hi anchor : ℝ}
    (W : CauchyArcData P V κ ℓ)
    (hSupp : A.support=Icc 0 ℓ)
    (hP : EqOn A.point P A.support) (hV : EqOn A.tangent V A.support)
    (hInj : InjOn A.point A.support)
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let h := fun t : ℝ => (P t).im
    (Icc 0 ℓ ∩ h ⁻¹' H).Finite →
    h 0∈H → h ℓ∈H →
    (∀ t∈Ioo 0 ℓ, (V t).im=0→h t∈H) →
    ∃ rows : D8HeightBandArcRows A.closedSource lo hi, D8NativeHeightBandFragments A H rows := by
  intro h hF h0 h1 hStat
  obtain ⟨acc,hAcc,_⟩ := W.tangentDeriv
  have hP' : EqOn P A.point (Icc 0 ℓ) := by
    intro t ht
    exact (hP (hSupp.symm ▸ ht)).symm
  have hV' : EqOn V A.tangent (Icc 0 ℓ) := by
    intro t ht
    exact (hV (hSupp.symm ▸ ht)).symm
  have hStat' : ∀ t∈Ioo 0 ℓ, (A.tangent t).im=0 → h t∈H := by
    intro t ht hT
    rw [←hV' (Ioo_subset_Icc_self ht)] at hT
    exact hStat t ht hT
  obtain ⟨rows,hRows⟩ := actual_bounded_native_source_height_band_rows_with_fragments
    A W.length_nonneg hSupp hInj P V acc hP' hV' W.curveDeriv
    (fun t ht => hAcc t (Ioo_subset_Icc_self ht))
    hAnchor hGap hF h0 h1 hStat'
  refine ⟨rows,?_⟩
  dsimp only [D8NativeHeightBandFragments]
  intro i
  obtain ⟨l,r,inv,hl,hlr,hr,hL,hR,hGap',hMono,hInv⟩ := hRows i
  have hBranch : Icc l r ⊆ A.support := by
    rw [hSupp]
    exact Icc_subset_Icc hl hr
  have hEq (t : ℝ) (ht : t∈Icc l r) : (A.point t).im=h t :=
    congrArg Complex.im (hP (hBranch ht))
  refine ⟨l,r,inv,hBranch,hlr,?_,?_,?_,?_,?_⟩
  · change (A.point l).im∈H
    rw [hEq l ⟨le_rfl,hlr.le⟩]
    exact hL
  · change (A.point r).im∈H
    rw [hEq r ⟨hlr.le,le_rfl⟩]
    exact hR
  · apply Set.disjoint_left.mpr
    intro t ht hb
    change (A.point t).im∈H at hb
    rw [hEq t (Ioo_subset_Icc_self ht)] at hb
    exact Set.disjoint_left.mp hGap' ht hb
  · rcases hMono with hm|hm
    · left
      intro s hs t ht hst
      change (A.point s).im < (A.point t).im
      rw [hEq s hs,hEq t ht]
      exact hm hs ht hst
    · right
      intro s hs t ht hst
      change (A.point t).im < (A.point s).im
      rw [hEq s hs,hEq t ht]
      exact hm hs ht hst
  · intro v hv
    obtain ⟨hIn,hY,hPos,hSlope,hSpeed,hDeriv⟩ := hInv v hv
    refine ⟨hIn,?_,hPos,hSlope,hSpeed,hDeriv⟩
    change (A.point (inv v)).im=v
    rw [hEq (inv v) (Ioo_subset_Icc_self hIn)]
    exact hY

theorem actual_refined_native_height_band_rows_with_fragments
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (i : Fin W.cells.count)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let h := fun s : ℝ => (W.parentPoint (W.start i+s)).im
    (Icc 0 W.length ∩ h ⁻¹' H).Finite →
    h 0∈H → h W.length∈H →
    (∀ s∈Ioo 0 W.length, (W.parentTangent (W.start i+s)).im=0→h s∈H) →
    ∃ rows : D8HeightBandArcRows (W.cells.source i).closedSource lo hi,
      D8NativeHeightBandFragments (W.cells.source i) H rows := by
  intro h hF h0 h1 hStat
  let C := W.chart i
  exact actual_native_short_cell_height_band_rows_with_fragments C.shortData C.support C.point C.tangent
    (W.cells.injective i) hAnchor hGap hF h0 h1 hStat

theorem actual_native_endpoint_collar_height_band_rows_with_fragments
    (E : CauchyLensEndpointAssemblyData) (k : Bool) {lo hi anchor : ℝ}
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let idx : CauchyLensEndpointPiece := Sum.inr (some k)
    let C := E.collar k
    let h := fun s : ℝ => (C.point s).im
    (Icc 0 C.len ∩ h ⁻¹' H).Finite →
    h 0∈H → h C.len∈H →
    (∀ s∈Ioo 0 C.len, (C.velocity s).im=0→h s∈H) →
    ∃ rows : D8HeightBandArcRows (E.analyticSource idx).closedSource lo hi,
      D8NativeHeightBandFragments (E.analyticSource idx) H rows := by
  intro idx C h hF h0 h1 hStat
  let A := E.analyticSource idx
  have hSupp : A.support=Icc 0 C.len := E.analyticSource_support idx
  have hP : EqOn A.point C.point A.support := by
    rw [hSupp]
    exact E.analyticSource_point idx
  have hV : EqOn A.tangent C.velocity A.support := by
    rw [hSupp]
    exact E.analyticSource_tangent idx
  exact actual_native_short_cell_height_band_rows_with_fragments (C.shortData (E.short k)) hSupp hP hV
    (E.analyticSource_injOn_support idx) hAnchor hGap hF h0 h1 hStat

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_short_cell_height_band_rows_with_fragments
#print axioms Nuttall.DeficitI.actual_refined_native_height_band_rows_with_fragments
#print axioms Nuttall.DeficitI.actual_native_endpoint_collar_height_band_rows_with_fragments
