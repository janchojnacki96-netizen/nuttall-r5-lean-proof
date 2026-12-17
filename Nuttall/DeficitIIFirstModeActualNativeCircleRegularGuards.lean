import Nuttall.DeficitIIFirstModeNativeCircleCalendarGuards
import Nuttall.DeficitIActualRegularAugmentedEdgeOriginalSourceClear
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI CurvedRoot LensCommonCollar TruncatedDeformation LowerEndpointGraph
noncomputable section
set_option autoImplicit false

/-- At one regular native circle height, obtain the simultaneous physical
guards needed by the first-mode common-row and Airy parametrix germ.
The old vertical segments and original rays are also excluded. -/
theorem firstMode_actual_native_circle_regular_guards
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {Lc : Bool→ℂ→ℂ} {r S dl dh K : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (Lc t)
      (r t) (S t) (dl t) (dh t) (K t))
    (C₁ a b : ℝ) (χ : ℝ→ℝ) (marks : Set ℝ)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (h0 : (0:ℝ)∈marks)
    (j : D8StoppedArcIndex E M R) (tip : Bool) (slot : Fin 24)
    (hParent : j.1=Sum.inl (tip,Sum.inl slot))
    (hCut : C₁*(E tip).ρ ≤ S tip)
    (hAxis : ∀ t∈Icc 0 (S tip), (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ)
    (X : ℝ → ℝ) {lo hi y : ℝ}
    (hy : y∈Ioo lo hi) (hReg : y∉marks) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let T := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    let w := cartPoint (X y) y
    (∀ i k, i≠k → ∀ v∈T i∩T k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection k)) C₁ (E tip).ρ →
      v.im∈marks) →
    (∀ t∈Ioo lo hi, cartPoint (X t) t∈(A j).closedSource) →
    ‖w-(E tip).chart.tip‖=(E tip).ρ ∧
    w∉range (physicalMomentPoint a b χ) ∧ w.im≠0 ∧ w∉curvedCut b χ ∧
    w∉d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ := by
  intro A T w hContact hOld hAux hRow
  have hwY : w.im=y := cartPoint_im _ _
  have hRegular : w.im∉marks := by rwa [hwY]
  have hw : w∈(A j).closedSource := hRow y hy
  have hwT : w∈T (Sum.inl j) := hw
  have hNotRay (k : D8StoppedArcIndex E M R) (t : Bool)
      (hk : k.1=Sum.inl (t,Sum.inr none)) :
      (Sum.inl j : D8AugmentedHeightParent E M R) ≠ Sum.inl k := by
    intro he
    have hh := congrArg (fun i : D8StoppedArcIndex E M R => i.1) (Sum.inl.inj he)
    rw [hParent,hk] at hh
    simp at hh
  have hSrc := actual_regular_augmented_edge_off_original_source E M R D C₁ a b χ marks
    hEnds hTip hOut (Sum.inl j) (z:=w) (by simp) (fun _ => by simp)
    hNotRay hRegular hContact hwT
  have hSide := firstMode_native_regular_height_off_cut_and_sector_interfaces (D tip)
    hCut hAxis hOld hAux hw hRegular
  have hCirc := actual_stopped_atlas_native_circle_row_sphere E M R j tip slot hParent X hRow
  exact ⟨hCirc y hy,hSrc,(fun he => hRegular (he.symm ▸ h0)),hSide.1,hSide.2⟩

end
end Nuttall.DeficitII
