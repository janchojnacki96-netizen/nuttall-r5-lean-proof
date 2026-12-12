import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier

namespace Nuttall.DeficitI

open Complex Set LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open LensHorizontalOverlap LensEndpointActualLift LensActualEndpointSupport CurvedRoot
open RightStripBoundary RightStripGlobalGraph TruncatedDeformation
noncomputable section
set_option autoImplicit false

/-- The actual stopped collar/turn/parallel support misses the old cut. The
native stop can only shorten the same frame's certified model support. -/
theorem D10ActualNativeGeometry.endpoint_support_disjoint_old_cut
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (tip bank : Bool) :
    let D := (J.frame tip).D
    let j := endpointLensUpper tip bank
    let start := ((J.frame tip).E.collar j).start
    let stop := if tip then J.stopU bank else J.stopL bank
    Disjoint (D.Z '' modelSupport ρ Q.c₁ Q.C₁ start stop j)
      (curvedCut (p 1) (supportCut p X)) := by
  intro D j start stop
  have hStop : stop≤Q.upper := by
    cases tip
    · exact (J.stops bank).1.2.le
    · exact (J.stops bank).2.2.le
  apply Set.disjoint_left.mpr
  rintro w ⟨l,hl,rfl⟩ hk
  have hl' : l∈modelSupport ρ Q.c₁ Q.C₁ start Q.upper j := by
    rcases hl with (h|h)|⟨t,ht,rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨t,⟨ht.1,ht.2.trans hStop⟩,rfl⟩
  exact (((J.frame tip).bank bank).2.2.2.2.2.2.2.2 l hl').1 hk

/-- The native bank has no old-cut contacts. Only the two actual splice
rail clearances remain as inputs; the central rail is literally displaced
by a nonzero signed aperture. -/
theorem D10ActualNativeGeometry.native_bank_disjoint_old_cut
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0<ρ) :
    let Z := fun tip => (J.frame tip).D.Z
    let E := J.contour.E
    let χ := supportCut p X
    (∀ (bank : Bool) (y : ℝ), y ∈ Icc (d10NativeFixedStart Q Z false) (d10NativeFixedEnd Q Z false) →
      d10NativeLowerGraph Q Z ρ χ bank y≠χ y) →
    (∀ (bank : Bool) (y : ℝ), y ∈ Icc (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true) →
      d10NativeUpperGraph Q Z ρ χ bank y≠χ y) →
    ∀ bank, Disjoint (d8StoppedNativeBankCarrier E J.N bank) (curvedCut (p 1) χ) := by
  intro Z E χ hLower hUpper bank
  let side := fun tip => endpointLensUpper tip bank
  let start := fun tip => ((E tip).collar (side tip)).start
  let stop : Bool → ℝ := fun tip => if tip then J.stopU bank else J.stopL bank
  let Rcut := curvedCut (p 1) χ
  have hSupport (tip : Bool) :=
    J.endpoint_support_disjoint_old_cut tip bank
  have hRail (g : ℝ→ℝ) (lo hi : ℝ) (h : ∀ y∈Icc lo hi, g y≠χ y) :
      Disjoint (graphPoint g '' Icc lo hi) Rcut := by
    apply Set.disjoint_left.mpr
    rintro w ⟨y,hy,rfl⟩ hw
    exact h y hy (by simpa [graphPoint, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im] using hw.2)
  have hCollar (tip : Bool) : Disjoint (d8StoppedCollarCarrier E tip bank) Rcut := by
    rw [d8StoppedCollarCarrier_eq_radial_image E tip bank (J.frame tip).Z_eq
      ((J.frame tip).collarStop (side tip))]
    exact (hSupport tip).mono_left (Set.image_mono fun _ hz => Or.inl (Or.inl hz))
  change Disjoint ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
    ⋃ j, (J.N bank j).closedSource) Rcut
  apply Set.disjoint_left.mpr
  rintro w ((hw|hw)|hw) hk
  · exact (Set.disjoint_left.mp (hCollar false)) hw hk
  · exact (Set.disjoint_left.mp (hCollar true)) hw hk
  · obtain ⟨k,hw⟩ := Set.mem_iUnion.mp hw
    rcases k with ⟨tip,par⟩|k
    · cases tip <;> cases par
      · rw [(J.labels bank).lowerTurn] at hw
        exact Set.disjoint_left.mp (hSupport false) (Set.image_mono (fun _ h => Or.inl (Or.inr h)) hw) hk
      · rw [(J.labels bank).lowerParallel] at hw
        exact Set.disjoint_left.mp (hSupport false) (Set.image_mono (fun _ h => Or.inr h) hw) hk
      · rw [(J.labels bank).upperTurn] at hw
        exact Set.disjoint_left.mp (hSupport true) (Set.image_mono (fun _ h => Or.inl (Or.inr h)) hw) hk
      · rw [(J.labels bank).upperParallel] at hw
        exact Set.disjoint_left.mp (hSupport true) (Set.image_mono (fun _ h => Or.inr h) hw) hk
    · cases k with
      | none =>
        rw [(J.labels bank).centralMiddle] at hw
        have hc := hRail (d10NativeCenterGraph ρ χ bank) (d10NativeFixedEnd Q Z false)
          (-d10NativeFixedEnd Q Z true) (fun y _ => by
            unfold d10NativeCenterGraph
            cases bank <;> simp [sideSign] <;> linarith only [hρ])
        exact Set.disjoint_left.mp hc hw hk
      | some side =>
        cases side
        · rw [(J.labels bank).lowerMiddle] at hw
          exact Set.disjoint_left.mp (hRail _ _ _ (hLower bank)) hw hk
        · rw [(J.labels bank).upperMiddle] at hw
          exact Set.disjoint_left.mp (hRail _ _ _ (hUpper bank)) hw hk

/-- Consequently the full native old-K intersection is finite: the only
possible old-K contacts are the finitely many frame-circle contacts. -/
theorem exists_actual_native_old_cut_contact_radius
    (C E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ η>0, ∀ {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
      {p : PhaseParameterVector} {circle : Bool→ℝ},
    p∈saddleParamDomain C E₀ → RightAnchor C E₀ X →
    ∀ (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle),
      0<ρ → ρ≤η →
      let Z := fun tip => (J.frame tip).D.Z
      let E := J.contour.E
      let χ := supportCut p X
      (∀ (bank : Bool) (y : ℝ), y ∈ Icc (d10NativeFixedStart Q Z false) (d10NativeFixedEnd Q Z false) →
        d10NativeLowerGraph Q Z ρ χ bank y≠χ y) →
      (∀ (bank : Bool) (y : ℝ), y ∈ Icc (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true) →
        d10NativeUpperGraph Q Z ρ χ bank y≠χ y) →
      ∀ i : D8StoppedArcIndex E J.N J.R,
        ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R) i).closedSource ∩
          curvedCut (p 1) χ).Finite := by
  obtain ⟨η,hη,hF⟩ := exists_actualStoppedArc_curvedCut_finite_contacts C E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro Q dlo dhi X ρ R₀ speed count p circle hp hX J hρ hCap Z E χ hL hU
  exact hF p X hp hX E (fun t => (J.frame t).center) J.contour.hOut
    (fun t => (J.frame t).radius.trans_le hCap) J.N J.R
    (J.native_bank_disjoint_old_cut hρ hL hU)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.endpoint_support_disjoint_old_cut
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_bank_disjoint_old_cut
#print axioms Nuttall.DeficitI.exists_actual_native_old_cut_contact_radius
