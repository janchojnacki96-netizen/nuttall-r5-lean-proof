import Nuttall.DeficitIActualStoppedNativeHeightBandFamilyWithFragments
import Nuttall.DeficitIActualStoppedNativeUnifiedHeightEvents

/-! Reuse one calendar in literal stopped-native arclength. Model
descriptions of a collar or refined child are read through the same
point/tangent only on its certified support. -/
namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section
set_option autoImplicit false

private theorem actual_native_marks_to_bounded_piece
    {A : CauchyAnalyticSource} {P V : ℝ → ℂ} {L : ℝ} {H : Set ℝ}
    (hL : 0 ≤ L) (hSupp : A.support=Icc 0 L)
    (hP : EqOn A.point P A.support) (hV : EqOn A.tangent V A.support)
    (hF : (A.support ∩ (fun s : ℝ => (A.point s).im) ⁻¹' H).Finite)
    (h0 : (A.point 0).im∈H) (h1 : (A.point L).im∈H)
    (hStat : ∀ s∈A.support, (A.tangent s).im=0 → (A.point s).im∈H) :
    (Icc 0 L ∩ (fun s : ℝ => (P s).im) ⁻¹' H).Finite ∧
      (P 0).im∈H ∧ (P L).im∈H ∧
      ∀ s∈Ioo 0 L, (V s).im=0 → (P s).im∈H := by
  have hS (s : ℝ) (hs : s∈Icc 0 L) : s∈A.support := hSupp.symm ▸ hs
  refine ⟨?_,?_,?_,?_⟩
  · apply hF.subset
    intro s hs
    refine ⟨hS s hs.1,?_⟩
    change (A.point s).im∈H
    rw [hP (hS s hs.1)]
    exact hs.2
  · rw [←hP (hS 0 ⟨le_rfl,hL⟩)]
    exact h0
  · rw [←hP (hS L ⟨hL,le_rfl⟩)]
    exact h1
  · intro s hs hv
    have hm := hS s (Ioo_subset_Icc_self hs)
    rw [←hP hm]
    apply hStat s hm
    rwa [hV hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem actual_stopped_native_height_band_family_from_literal_event_marks
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {lo hi anchor : ℝ} (ha : anchor∈Ioo lo hi) {H : Set ℝ} (hH : H.Finite)
    (hGap : Disjoint (Ioo lo hi) H) (hLo : lo∈H) (hHi : hi∈H)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (hRay : ∀ tip, ((E tip).outRay 0).im∈H)
    (hExtrema : ∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    (∀ j, ((A j).point 0).im∈H ∧ ((A j).point (d8StoppedNativeHeightEndpoint E M R j)).im∈H) →
    (∀ j, ((A j).support ∩ (fun s : ℝ => ((A j).point s).im) ⁻¹' H).Finite) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈H) →
    ∃ rows : ∀ j : D8StoppedArcIndex E M R, D8HeightBandArcRows (A j).closedSource lo hi,
      ∀ j, D8ActualNativeBandFragments (A j) H (rows j) := by
  intro A hEnds hF hStat
  have hCircle (tip : Bool) (i : Fin 24) :
      ((E tip).cellPoint i 0).im∈H ∧
        ((E tip).cellPoint i ((E tip).cellLen i)).im∈H := by
    let p : D8StoppedContourIndex ι := Sum.inl (tip,Sum.inl i)
    let j : D8StoppedArcIndex E M R := ⟨p,⟨0,by change 0 < 1; decide⟩⟩
    let E₀ := E tip
    let k : CauchyLensEndpointPiece := Sum.inl i
    have h0 : ((A j).point 0).im∈H := (hEnds j).1
    have h1 : ((A j).point (E₀.cellLen i)).im∈H := (hEnds j).2
    have hL : 0 ≤ E₀.cellLen i := (E₀.cellFinite i).length_nonneg
    have hp0 : (A j).point 0=E₀.cellPoint i 0 :=
      E₀.analyticSource_point k ⟨le_rfl,hL⟩
    have hp1 : (A j).point (E₀.cellLen i)=E₀.cellPoint i (E₀.cellLen i) :=
      E₀.analyticSource_point k ⟨hL,le_rfl⟩
    rw [hp0] at h0
    rw [hp1] at h1
    exact ⟨h0,h1⟩
  apply actual_stopped_native_height_band_family_with_fragments E M R ha hH hGap hLo hHi
    hOut hRay hCircle hExtrema
  · intro tip k C y
    let p : D8StoppedContourIndex ι := Sum.inl (tip,Sum.inr (some k))
    let j : D8StoppedArcIndex E M R := ⟨p,⟨0,by change 0 < 1; decide⟩⟩
    let A₀ := (E tip).analyticSource (Sum.inr (some k))
    have hS : A₀.support=Icc 0 C.len := (E tip).analyticSource_support (Sum.inr (some k))
    have hP : EqOn A₀.point C.point A₀.support := by
      rw [hS]
      exact (E tip).analyticSource_point (Sum.inr (some k))
    have hV : EqOn A₀.tangent C.velocity A₀.support := by
      rw [hS]
      exact (E tip).analyticSource_tangent (Sum.inr (some k))
    exact actual_native_marks_to_bounded_piece C.finiteData.length_nonneg hS hP hV
      (hF j) (hEnds j).1 (hEnds j).2 (hStat j)
  · intro bank parent i W y
    let j : D8StoppedArcIndex E M R := ⟨Sum.inr (bank,parent),i⟩
    let C := W.chart i
    exact actual_native_marks_to_bounded_piece C.shortData.length_nonneg C.support C.point C.tangent
      (hF j) (hEnds j).1 (hEnds j).2 (hStat j)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_height_band_family_from_literal_event_marks
