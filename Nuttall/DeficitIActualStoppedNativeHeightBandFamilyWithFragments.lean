import Nuttall.DeficitIActualNativeShortCellHeightBandFragments
import Nuttall.DeficitIActualNativeCircleHeightBandRowsWithFragments
import Nuttall.DeficitIActualNativeRayHeightBandFragments
import Nuttall.DeficitICauchyActualRefinedDiagonalFamily

/-! Actual unpadded native rows entering the one ordered square band.
The same retained inverse gives both native trim and the ordinary
point/tangent data used by the geometric edge integrals. -/
namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation
open scoped Topology
noncomputable section
set_option autoImplicit false

def D8ActualNativeBandFragments (A : CauchyAnalyticSource) (H : Set ℝ)
    {lo hi : ℝ} (rows : D8HeightBandArcRows A.closedSource lo hi) : Prop :=
  let y := fun s : ℝ => (A.point s).im
  ∀ j : Fin rows.count, ∃ (l r : ℝ) (inv : ℝ → ℝ),
    Ioo l r ⊆ A.support ∧ l < r ∧ y l∈H ∧ y r∈H ∧
    Disjoint (Ioo l r) (y ⁻¹' H) ∧
    (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) ∧
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) ∧
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) ∧
    ∀ v∈Ioo lo hi,
      inv v∈Ioo l r ∧ y (inv v)=v ∧ A.point (inv v)=cartPoint (rows.X j v) v ∧
      rows.X₁ j v=(A.tangent (inv v)).re/(A.tangent (inv v)).im ∧
      (A.tangent (inv v)).im≠0 ∧ HasDerivAt inv ((A.tangent (inv v)).im)⁻¹ v

private theorem actual_native_fragment_jets
    {A : CauchyAnalyticSource} {P V : ℝ → ℂ} {l r : ℝ}
    (hS : Ioo l r ⊆ A.support)
    (hP : EqOn A.point P A.support) (hV : EqOn A.tangent V A.support)
    (hd : ∀ s∈Ioo l r, HasDerivAt P (V s) s)
    (hc : ∀ s∈Ioo l r, ∃ acc : ℂ, HasDerivAt V acc s) :
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) ∧
      ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) := by
  have he (s : ℝ) (hs : s∈Ioo l r) : A.point =ᶠ[𝓝 s] P := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hP (hS ht)
  have hv (s : ℝ) (hs : s∈Ioo l r) : A.tangent =ᶠ[𝓝 s] V := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact hV (hS ht)
  refine ⟨?_,?_⟩
  · intro s hs
    rw [hV (hS hs)]
    exact (hd s hs).congr_of_eventuallyEq (he s hs)
  · intro s hs
    obtain ⟨acc,hAcc⟩ := hc s hs
    have hAt : ContinuousAt A.tangent s := (hAcc.congr_of_eventuallyEq (hv s hs)).continuousAt
    have hIm : ContinuousAt Complex.im (A.tangent s) := Complex.continuous_im.continuousAt
    exact (hIm.comp hAt).continuousWithinAt

private theorem actual_native_bounded_fragments_jets
    {A : CauchyAnalyticSource} {P V : ℝ → ℂ} {κ L lo hi : ℝ} {H : Set ℝ}
    {rows : D8HeightBandArcRows A.closedSource lo hi}
    (W : CauchyArcData P V κ L) (hSupport : A.support=Icc 0 L)
    (hP : EqOn A.point P A.support) (hV : EqOn A.tangent V A.support)
    (hr : D8NativeHeightBandFragments A H rows) :
    D8ActualNativeBandFragments A H rows := by
  dsimp only [D8ActualNativeBandFragments]
  intro j
  obtain ⟨l,r,inv,hC,hlr,hL,hR,hG,hMono,hInv⟩ := hr j
  have hS : Ioo l r ⊆ A.support := Ioo_subset_Icc_self.trans hC
  obtain ⟨acc,hAcc,_⟩ := W.tangentDeriv
  have hI (s : ℝ) (hs : s∈Ioo l r) : s∈Icc 0 L := hSupport ▸ hS hs
  obtain ⟨hd,hc⟩ := actual_native_fragment_jets hS hP hV
    (fun s hs => W.curveDeriv s (hI s hs))
    (fun s hs => ⟨acc s,hAcc s (hI s hs)⟩)
  exact ⟨l,r,inv,hS,hlr,hL,hR,hG,hMono,hd,hc,hInv⟩

set_option maxHeartbeats 1900000 in
private theorem actual_native_circle_fragments_jet_rows
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {lo hi anchor : ℝ} (ha : anchor∈Ioo lo hi) {H : Set ℝ} (hF : H.Finite)
    (hG : Disjoint (Ioo lo hi) H)
    (hL : (E.cellPoint i 0).im∈H) (hR : (E.cellPoint i (E.cellLen i)).im∈H)
    (hDown : E.chart.tip.im-E.ρ∈H) (hUp : E.chart.tip.im+E.ρ∈H) :
    ∃ rows : D8HeightBandArcRows (E.analyticSource (Sum.inl i)).closedSource lo hi,
      D8ActualNativeBandFragments (E.analyticSource (Sum.inl i)) H rows := by
  let j : CauchyLensEndpointPiece := Sum.inl i
  let A := E.analyticSource j
  have hS : A.support=Icc 0 (E.cellLen i) := E.analyticSource_support j
  have hP : EqOn A.point (E.cellPoint i) A.support := by
    rw [hS]
    exact E.analyticSource_point j
  have hV : EqOn A.tangent (E.cellVel i) A.support := by
    rw [hS]
    exact E.analyticSource_tangent j
  obtain ⟨rows,hr⟩ := actual_native_circle_cell_height_band_rows_with_fragments
    E i ha hF hG hL hR hDown hUp
  refine ⟨rows,actual_native_bounded_fragments_jets (E.cellShort i) hS hP hV ?_⟩
  dsimp only [D8NativeHeightBandFragments]
  intro k
  obtain ⟨l,r,inv,hl,hlr,hrL,hLeft,hRight,hB,hM,hI⟩ := hr k
  have hC : Icc l r ⊆ A.support := by rw [hS]; exact Icc_subset_Icc hl hrL
  have he (t : ℝ) (ht : t∈Icc l r) : (A.point t).im=(E.cellPoint i t).im :=
    congrArg Complex.im (hP (hC ht))
  refine ⟨l,r,inv,hC,hlr,?_,?_,?_,?_,?_⟩
  · rw [he l ⟨le_rfl,hlr.le⟩]
    exact hLeft
  · rw [he r ⟨hlr.le,le_rfl⟩]
    exact hRight
  · apply Set.disjoint_left.mpr
    intro t ht hy
    change (A.point t).im∈H at hy
    rw [he t (Ioo_subset_Icc_self ht)] at hy
    exact Set.disjoint_left.mp hB ht hy
  · rcases hM with hm|hm
    · left
      intro s hs t ht hst
      change (A.point s).im < (A.point t).im
      rw [he s hs,he t ht]
      exact hm hs ht hst
    · right
      intro s hs t ht hst
      change (A.point t).im < (A.point s).im
      rw [he s hs,he t ht]
      exact hm hs ht hst
  · intro v hv
    obtain ⟨hIn,hY,hPoint,hSlope,hNonzero,hDeriv⟩ := hI v hv
    exact ⟨hIn,(he (inv v) (Ioo_subset_Icc_self hIn)).trans hY,
      hPoint,hSlope,hNonzero,hDeriv⟩

set_option maxHeartbeats 1900000 in
private theorem actual_native_ray_fragments_jet_rows
    (E : CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : E.o=if tip then I else -I)
    {lo hi anchor : ℝ} (ha : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (hEvent : (E.outRay 0).im∈H)
    (hL : lo∈H) (hR : hi∈H) :
    ∃ rows : D8HeightBandArcRows (E.analyticSource (Sum.inr none)).closedSource lo hi,
      D8ActualNativeBandFragments (E.analyticSource (Sum.inr none)) H rows := by
  let k : CauchyLensEndpointPiece := Sum.inr none
  let A := E.analyticSource k
  have hP : EqOn A.point E.outRay A.support := by
    intro s hs
    exact E.analyticSource_point k (E.analyticSource_support k ▸ hs)
  have hV : EqOn A.tangent (fun _ : ℝ => E.o) A.support := by
    intro s hs
    exact E.analyticSource_tangent k (E.analyticSource_support k ▸ hs)
  obtain ⟨rows,_,_,hr⟩ := actual_native_ray_height_band_rows_with_fragments E tip hOut ha hGap hEvent hL hR
  refine ⟨rows,?_⟩
  dsimp only [D8ActualNativeBandFragments]
  intro j
  obtain ⟨l,r,inv,hS,hlr,hlo,hhi,hB,hM,hI⟩ := hr j
  obtain ⟨hd,hc⟩ := actual_native_fragment_jets hS hP hV
    (fun s _ => cauchyCircleOutRay_hasDerivAt E.chart.tip E.o E.ρ s)
    (fun s _ => ⟨0,hasDerivAt_const s (E.o)⟩)
  exact ⟨l,r,inv,hS,hlr,hlo,hhi,hB,hM,hd,hc,hI⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem actual_stopped_native_height_band_family_with_fragments
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {lo hi anchor : ℝ} (ha : anchor∈Ioo lo hi) {H : Set ℝ} (hF : H.Finite)
    (hGap : Disjoint (Ioo lo hi) H) (hLo : lo∈H) (hHi : hi∈H)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (hRay : ∀ tip, ((E tip).outRay 0).im∈H)
    (hCircle : ∀ tip i, ((E tip).cellPoint i 0).im∈H ∧
      ((E tip).cellPoint i ((E tip).cellLen i)).im∈H)
    (hExtrema : ∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H)
    (hCollar : ∀ tip k,
      let C := (E tip).collar k
      let y := fun s : ℝ => (C.point s).im
      (Icc 0 C.len ∩ y ⁻¹' H).Finite ∧ y 0∈H ∧ y C.len∈H ∧
        (∀ s∈Ioo 0 C.len, (C.velocity s).im=0→y s∈H))
    (hRefined : ∀ bank (parent : ι) (i : Fin (R bank parent).cells.count),
      let W := R bank parent
      let y := fun s : ℝ => (W.parentPoint (W.start i+s)).im
      (Icc 0 W.length ∩ y ⁻¹' H).Finite ∧ y 0∈H ∧ y W.length∈H ∧
        (∀ s∈Ioo 0 W.length, (W.parentTangent (W.start i+s)).im=0→y s∈H)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    ∃ rows : ∀ j : D8StoppedArcIndex E M R, D8HeightBandArcRows (A j).closedSource lo hi,
      ∀ j, D8ActualNativeBandFragments (A j) H (rows j) := by
  intro A
  classical
  have hex (j : D8StoppedArcIndex E M R) :
      ∃ rows : D8HeightBandArcRows (A j).closedSource lo hi,
        D8ActualNativeBandFragments (A j) H rows := by
    rcases j with ⟨p,j⟩
    rcases p with ⟨tip,p⟩|⟨bank,parent⟩
    · rcases p with i|p
      · exact actual_native_circle_fragments_jet_rows (E tip) i ha hF hGap
          (hCircle tip i).1 (hCircle tip i).2 (hExtrema tip).1 (hExtrema tip).2
      · rcases p with _|k
        · exact actual_native_ray_fragments_jet_rows (E tip) tip (hOut tip) ha hGap
            (hRay tip) hLo hHi
        · obtain ⟨hF',hL',hR',hCrit⟩ := hCollar tip k
          obtain ⟨rows,hr⟩ := actual_native_endpoint_collar_height_band_rows_with_fragments
            (E tip) k ha hGap hF' hL' hR' hCrit
          let A₀ := (E tip).analyticSource (Sum.inr (some k))
          let C := (E tip).collar k
          have hS : A₀.support=Icc 0 C.len := (E tip).analyticSource_support (Sum.inr (some k))
          have hP : EqOn A₀.point C.point A₀.support := by
            rw [hS]
            exact (E tip).analyticSource_point (Sum.inr (some k))
          have hV : EqOn A₀.tangent C.velocity A₀.support := by
            rw [hS]
            exact (E tip).analyticSource_tangent (Sum.inr (some k))
          exact ⟨rows,actual_native_bounded_fragments_jets
            (C.shortData ((E tip).short k)) hS hP hV hr⟩
    · obtain ⟨hF',hL',hR',hCrit⟩ := hRefined bank parent j
      let W := R bank parent
      let C := W.chart j
      obtain ⟨rows,hr⟩ := actual_refined_native_height_band_rows_with_fragments
        W j ha hGap hF' hL' hR' hCrit
      exact ⟨rows,actual_native_bounded_fragments_jets C.shortData C.support C.point C.tangent hr⟩
  choose rows hrows using hex
  exact ⟨rows,hrows⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_height_band_family_with_fragments
