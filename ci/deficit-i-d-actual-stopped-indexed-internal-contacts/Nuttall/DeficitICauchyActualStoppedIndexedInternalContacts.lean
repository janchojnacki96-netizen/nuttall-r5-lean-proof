import Nuttall.DeficitICauchyActualInternalSectorContactTransfer
import Nuttall.DeficitICauchyActualNonCircleCutContacts
import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICurvedGraphComplement

/-! Actual full stopped contour parent/refinement index. These are
finite-contact facts with internal interfaces, not additional directed
sources. The true carrier, orientations and normal displacements that
D9/D10 already use are unchanged. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open CurvedRoot CurvedGraphComplement RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensActualEndpointSupport LensHorizontalOverlap

noncomputable section
set_option autoImplicit false

/-- The bank carrier built in the actual native source-cover theorem.
It includes the old endpoint collars and the seven continuation parents. -/
def d8StoppedNativeBankCarrier {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (bank : Bool) : Set ℂ :=
  (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
    ⋃ j, (M bank j).closedSource

private theorem stoppedParent_collar_in_bank {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (tip j : Bool) :
    ∃ bank, ((E tip).analyticSource (.inr (some j))).closedSource ⊆
      d8StoppedNativeBankCarrier E M bank := by
  cases tip <;> cases j
  · refine ⟨false,?_⟩
    rw [(E false).collar_closedSource false]
    exact fun _ h => Or.inl (Or.inl h)
  · refine ⟨true,?_⟩
    rw [(E false).collar_closedSource true]
    exact fun _ h => Or.inl (Or.inl h)
  · refine ⟨true,?_⟩
    rw [(E true).collar_closedSource false]
    exact fun _ h => Or.inl (Or.inr h)
  · refine ⟨false,?_⟩
    rw [(E true).collar_closedSource true]
    exact fun _ h => Or.inl (Or.inr h)

/-- Use the exact, already verified native-bank carrier equality, not an
unrelated model support. Each side inherits the whole cut clearance from
its same physical chart, and the actual middle uses its strict rail order. -/
theorem d8StoppedNativeBankCarrier_disjoint_cut_of_model_middle {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource)
    (bank : Bool) {ZL ZU : ℂ→ℂ} {ρ c₁ C₁ aL aU qL qU yL yU b : ℝ}
    {jL jU : Bool} {g χ : ℝ→ℝ}
    (hCarrier : d8StoppedNativeBankCarrier E M bank =
      ((ZL '' modelSupport ρ c₁ C₁ aL qL jL) ∪ (ZU '' modelSupport ρ c₁ C₁ aU qU jU)) ∪
        (graphPoint g '' Icc yL yU))
    (hLower : Disjoint (ZL '' modelSupport ρ c₁ C₁ aL qL jL) (curvedCut b χ))
    (hUpper : Disjoint (ZU '' modelSupport ρ c₁ C₁ aU qU jU) (curvedCut b χ))
    (hMiddle : ∀ y∈Icc yL yU, g y<χ y ∨ χ y<g y) :
    Disjoint (d8StoppedNativeBankCarrier E M bank) (curvedCut b χ) := by
  rw [hCarrier]
  have hC := d8ActualMiddleGraph_disjoint_cut (b:=b) hMiddle
  apply Set.disjoint_left.mpr
  rintro z ((h|h)|h) hz
  · exact Set.disjoint_left.mp hLower h hz
  · exact Set.disjoint_left.mp hUpper h hz
  · exact Set.disjoint_left.mp hC h hz

theorem d8ActualStoppedArc_internalSectors_finite_contacts
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K C₁ : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : ∀ tip, C₁*(E tip).ρ≤S)
    (hRadius : ∀ bank tip z, z∈d8StoppedNativeBankCarrier E M bank →
      (E tip).ρ≤‖z-(E tip).chart.tip‖)
    (i : D8StoppedArcIndex E M R) :
    let J := d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
      d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ
    ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i).closedSource ∩ J).Finite := by
  intro J
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨bank,j⟩
  · change (((E tip).analyticSource p).closedSource ∩ J).Finite
    exact d8ActualFrames_internalSectorUnion_finite_contacts E D hFrames hdhi hC hCut tip p
  · change (((R bank j).cells.source k).closedSource ∩ J).Finite
    have hF := d8ActualExteriorCarrier_internalSectorUnion_finite_contacts E D hdhi hC hCut (hRadius bank)
    apply hF.subset
    intro z hz
    have hp := (R bank j).cells.source_subset_parent k hz.1
    exact ⟨Or.inr (mem_iUnion_of_mem j hp),hz.2⟩

/-- Uniform actual K contact gate for the canonical dependent index,
with the same frame and chart-selected bank carrier. The only whole-bank
hypothesis is K-disjointness of that literal carrier; it is supplied
from the true off-cut endpoint chart and strict middle graph bounds. -/
theorem exists_actualStoppedArc_curvedCut_finite_contacts (C E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E₀ →
      RightAnchor C E₀ X →
      ∀ (E : Bool → CauchyLensEndpointAssemblyData),
        (∀ tip, (E tip).chart.tip=d8CircleCenter (P 0) (P 1) tip) →
        (∀ tip, (E tip).o=(if tip then Complex.I else -Complex.I)) →
        (∀ tip, (E tip).ρ≤η) →
      ∀ {ι : Type} (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M),
      let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
      (∀ bank, Disjoint (d8StoppedNativeBankCarrier E M bank) (curvedCut (P 1) χ)) →
      ∀ i : D8StoppedArcIndex E M R,
      ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i).closedSource ∩
        curvedCut (P 1) χ).Finite := by
  obtain ⟨η,hη,hF⟩ := exists_nativeCircle_originalSource_finite_contacts C E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro P X hP hX E hA hV hρ ι M R χ hLip i
  have hL : χ (-P 1)=P 0 := by
    simpa only [neg_one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X (-1) (Or.inr rfl)
  have hR : χ (P 1)=P 0 := by
    simpa only [one_mul] using
      closedZeroCoordinate_tip (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X 1 (Or.inl rfl)
  have hK : curvedCut (P 1) χ ⊆ range (physicalMomentPoint (P 0) (P 1) χ) := by
    rw [physicalMomentPoint_range_eq ⟨hL,hR⟩]
    exact fun _ hz => Or.inl hz
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨bank,j⟩
  · change (((E tip).analyticSource p).closedSource ∩ curvedCut (P 1) χ).Finite
    rcases p with j|p
    · have hf := hF P X hP hX tip (E tip) (hA tip) (hρ tip) j
      exact hf.subset (fun _ hz => ⟨hz.1,hK hz.2⟩)
    cases p with
    | none =>
        have ht : (E tip).chart.tip.im=(if tip then P 1 else -(P 1)) := by
          rw [hA tip]
          cases tip <;> simp [d8CircleCenter,cauchyD8CircleCenter]
        have hd := (E tip).nativeRay_disjoint_cut (χ:=χ) tip ht (hV tip)
        apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
        intro z hz
        exact (Set.disjoint_left.mp hd hz.1 hz.2).elim
    | some j =>
        obtain ⟨bank,hB⟩ := stoppedParent_collar_in_bank E M tip j
        apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
        intro z hz
        exact (Set.disjoint_left.mp (hLip bank) (hB hz.1) hz.2).elim
  · change (((R bank j).cells.source k).closedSource ∩ curvedCut (P 1) χ).Finite
    apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
    intro z hz
    have hp := (R bank j).cells.source_subset_parent k hz.1
    exact (Set.disjoint_left.mp (hLip bank) (Or.inr (mem_iUnion_of_mem j hp)) hz.2).elim

def d8ActualCompactInternalInterfaces
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    (C₁ b : ℝ) (χ : ℝ→ℝ) : Set ℂ :=
  curvedCut b χ ∪ (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
    d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)

theorem d8ActualCompactInternalInterfaces_isCompact
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K C₁ b : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    {χ : ℝ→ℝ} (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, C₁*(E tip).ρ≤S) :
    IsCompact (d8ActualCompactInternalInterfaces E D C₁ b χ) := by
  have hc : IsCompact (curvedCut b χ) := by
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hχ
  exact hc.union ((d8InternalAirySectorInterfaces_isCompact (D false) (hCut false)).union
    (d8InternalAirySectorInterfaces_isCompact (D true) (hCut true)))

end
end Nuttall.DeficitI
