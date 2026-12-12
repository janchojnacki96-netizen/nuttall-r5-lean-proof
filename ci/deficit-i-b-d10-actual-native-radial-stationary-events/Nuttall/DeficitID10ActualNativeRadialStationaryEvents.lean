import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIActualNativeRefinedStationaryHeightRows

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open RightStripBoundary
noncomputable section
set_option autoImplicit false

/-- All actual transition and horizontal-parallel parents have a finite common
stationary height set on their exact refined supports. In particular, the
horizontal-model-line branches have no stationary height; turning branches use
their actual arclength jet, not the injectivity of the parallel height. -/
theorem D10ActualNativeGeometry.radial_stationary_height_marks
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi) :
    let E := J.contour.E
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    ∃ Y : Finset ℝ,
      ∀ bank tip par (i : Fin (J.R bank (Sum.inl (tip,par))).cells.count),
        let j : D8StoppedArcIndex E J.N J.R :=
          ⟨Sum.inr (bank,(Sum.inl (tip,par):D8StoppedLipParent)),i⟩
        ∀ s∈(A j).support, ((A j).tangent s).im=0 → ((A j).point s).im∈Y := by
  intro E A
  classical
  have hUpper : Q.upper<Q.S := by
    unfold Scales.upper
    linarith only [Q.t₁_lt_S]
  have hCap : 2*(Q.C₁*ρ)<Q.S :=
    (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hUpper)
  have hEach : ∀ bank tip par : Bool, ∃ Y : Set ℝ, Y.Finite ∧
      ∀ (i : Fin (J.R bank (Sum.inl (tip,par))).cells.count) s,
        s ∈ ((J.R bank (Sum.inl (tip,par))).cells.source i).support →
        (((J.R bank (Sum.inl (tip,par))).cells.source i).tangent s).im=0 →
        (((J.R bank (Sum.inl (tip,par))).cells.source i).point s).im∈Y := by
    intro bank tip par
    cases tip <;> cases par
    · have hT := actual_native_turn_child_stationary_levels (J.frame false).D (J.frame false).C
        (endpointLensUpper false bank) hρ hSmall hdlo hdhi hCap
        (J.R bank (Sum.inl (false,false))) (J.radial bank false).1
      exact ⟨_,hT.1,hT.2⟩
    · refine ⟨∅,finite_empty,?_⟩
      intro i s hs hst
      exact ((actual_native_parallel_child_nonstationary (J.frame false).D (J.frame false).C
        (endpointLensUpper false bank) hρ hSmall hdlo hdhi (J.stopLower bank).1
        ((J.stops bank).1.2.trans hUpper)
        (J.R bank (Sum.inl (false,true))) (J.radial bank true).1 i hs) hst).elim
    · have hT := actual_native_turn_child_stationary_levels (J.frame true).D (J.frame true).C
        (endpointLensUpper true bank) hρ hSmall hdlo hdhi hCap
        (J.R bank (Sum.inl (true,false))) (J.radial bank false).2
      exact ⟨_,hT.1,hT.2⟩
    · refine ⟨∅,finite_empty,?_⟩
      intro i s hs hst
      exact ((actual_native_parallel_child_nonstationary (J.frame true).D (J.frame true).C
        (endpointLensUpper true bank) hρ hSmall hdlo hdhi (J.stopLower bank).2
        ((J.stops bank).2.2.trans hUpper)
        (J.R bank (Sum.inl (true,true))) (J.radial bank true).2 i hs) hst).elim
  let Y := fun b t k => Classical.choose (hEach b t k)
  have hFin (bank tip par : Bool) : (Y bank tip par).Finite :=
    (Classical.choose_spec (hEach bank tip par)).1
  let marks : Set ℝ := ⋃ bank : Bool, ⋃ tip : Bool, ⋃ par : Bool, Y bank tip par
  have hMarks : marks.Finite :=
    Set.finite_iUnion (fun bank => Set.finite_iUnion (fun tip => Set.finite_iUnion (hFin bank tip)))
  refine ⟨hMarks.toFinset,?_⟩
  intro bank tip par i j s hs hz
  have hm := (Classical.choose_spec (hEach bank tip par)).2 i s hs hz
  exact hMarks.mem_toFinset.mpr
    (mem_iUnion_of_mem bank (mem_iUnion_of_mem tip (mem_iUnion_of_mem par hm)))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.radial_stationary_height_marks
