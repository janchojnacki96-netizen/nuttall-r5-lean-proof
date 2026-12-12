import Nuttall.DeficitICauchyPhysicalNativeRefinement
import Nuttall.DeficitICauchyNativeEndpointInjective
import Nuttall.DeficitICauchyActualCentralNativeShortSources

/-! Instantiate native physical refinement with the already checked
radial cells, true height cells and unmodified 27-source frame
members. No set choice changes the actual Cauchy support point,
arclength or orientation of a native cell. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI

/- A finite physical parent refinement whose exact shifted point and
tangent evidence survives the dependent cell index. -/
structure CauchyPhysicalNativeArcRefinement (A : CauchyAnalyticSource) where
  cells : CauchyPhysicalNativeCells A
  parentPoint : ℝ → ℂ
  parentTangent : ℝ → ℂ
  parentLength : ℝ
  curvature : ℝ
  length : ℝ
  start : Fin cells.count → ℝ
  parentCarrier : parentPoint '' Icc 0 parentLength = A.closedSource
  chart : ∀ i, CauchyNativeParentArcCell (cells.source i) parentPoint parentTangent
    parentLength (start i) curvature length

/-- The actual unpadded parent parametrization and the curvature/length
    scale used by the very same cell witness. Closed image equality alone
    deliberately does not produce these data. -/
structure CauchyPhysicalNativeArcRefinement.LiteralParent
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (γ v : ℝ → ℂ) (κ L : ℝ) : Prop where
  point : W.parentPoint = γ
  tangent : W.parentTangent = v
  parentLength : W.parentLength = L
  curvature : W.curvature = κ
  count : W.cells.count = cauchyArcSubdivision_count κ L
  length : W.length = cauchyArcSubdivision_length κ L

theorem CauchyPhysicalNativeArcRefinement.LiteralParent.cell
    {A : CauchyAnalyticSource} {W : CauchyPhysicalNativeArcRefinement A}
    {γ v : ℝ → ℂ} {κ L : ℝ} (H : W.LiteralParent γ v κ L)
    (i : Fin W.cells.count) :
    CauchyNativeParentArcCell (W.cells.source i) γ v L (W.start i) κ W.length := by
  have h := W.chart i
  rwa [H.point,H.tangent,H.parentLength,H.curvature] at h

theorem CauchyNativeParentArcCell.boundedParameterInterval
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (W : CauchyNativeParentArcCell A γ v L a κ m) :
    0 ≤ a ∧ a+m ≤ L := by
  have h0 : (0:ℝ) ∈ A.support := W.support.symm ▸ ⟨le_rfl,W.shortData.length_nonneg⟩
  have hm : m ∈ A.support := W.support.symm ▸ ⟨W.shortData.length_nonneg,le_rfl⟩
  exact ⟨by simpa only [add_zero] using (W.parentParameter_mem 0 h0).1,
    (W.parentParameter_mem m hm).2⟩

/-- Exact parent chart for one of the two added radial labels.
    The Boolean selects its native interval, never its physical orientation. -/
def CauchyPhysicalNativeArcRefinement.StoppedRadialLiteral
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K)
    (bank parallel : Bool) (ρ c₁ C₁ stop : ℝ) : Prop :=
  let d := C₁*ρ
  let a := if parallel then 2*d else d
  let e := if parallel then stop else 2*d
  let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ bank u)
  let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
  W.LiteralParent (cauchyCurveArclengthParam ψ w a (d/2) S)
    (cauchyCurveArclengthTangent w a (d/2) S)
    (d8LensSubdivisionCurvature dlo dhi K ρ C₁) (cauchyCurveArclength w a e)

namespace CauchyPhysicalNativeCells

variable {A : CauchyAnalyticSource}

def fromNativeShort {γ v : ℝ → ℂ} {κ L : ℝ}
    (R : D8NativeShortSubdivision γ v κ L) (hA : γ '' Icc 0 L = A.closedSource) :
    CauchyPhysicalNativeCells A where
  count := cauchyArcSubdivision_count κ L
  source := R.source
  carrier := R.carrier.trans hA
  injective := R.injective
  ownNormalMiss := R.ownNormalMiss
  finiteContacts := R.finiteContacts

def fromNativeHeight {ψ : ℝ → ℂ} {l r ρ : ℝ}
    (R : D8NativeCentralCells ψ l r ρ) (hA : ψ '' Icc l r = A.closedSource) :
    CauchyPhysicalNativeCells A where
  count := R.count
  source := R.source
  carrier := R.carrier.trans hA
  injective := R.injective
  ownNormalMiss := R.ownNormalMiss
  finiteContacts := R.finiteContacts

/-- Record the exact already checked γ,v, offsets and charts on the
same native short sources. No lift is inferred from an image. -/
def fromNativeShortWithArcCharts {γ v : ℝ → ℂ} {κ L : ℝ}
    (R : D8NativeShortSubdivision γ v κ L) (hA : γ '' Icc 0 L = A.closedSource) :
    CauchyPhysicalNativeArcRefinement A where
  cells := fromNativeShort R hA
  parentPoint := γ
  parentTangent := v
  parentLength := L
  curvature := κ
  length := cauchyArcSubdivision_length κ L
  start := cauchyArcSubdivision_start κ L
  parentCarrier := hA
  chart := R.cellChart

theorem nativeShort_literalParent {γ v : ℝ → ℂ} {κ L : ℝ}
    (N : D8NativeShortSubdivision γ v κ L) (hA : γ '' Icc 0 L = A.closedSource) :
    (fromNativeShortWithArcCharts N hA).LiteralParent γ v κ L :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def fromNativeHeightWithArcCharts {ψ : ℝ → ℂ} {l r ρ : ℝ}
    (R : D8NativeCentralCells ψ l r ρ) (hA : ψ '' Icc l r = A.closedSource) :
    CauchyPhysicalNativeArcRefinement A where
  cells := fromNativeHeight R hA
  parentPoint := R.parentPoint
  parentTangent := R.parentTangent
  parentLength := R.parentLength
  curvature := R.curvature
  length := R.length
  start := R.offset
  parentCarrier := R.parentCarrier.trans hA
  chart := R.cellChart

/-- Frame cells are already native short arcs or affine rays; they
are retained as one cell without merging or reparameterizing. -/
def fromFrame (E : CauchyLensEndpointAssemblyData) (k : CauchyLensEndpointPiece) :
    CauchyPhysicalNativeCells (E.analyticSource k) where
  count := 1
  source := fun _ => E.analyticSource k
  carrier := by
    ext z
    constructor
    · intro hz
      exact (mem_iUnion.mp hz).choose_spec
    · intro hz
      exact mem_iUnion_of_mem (0 : Fin 1) hz
  injective := fun _ => E.analyticSource_injOn_support k
  ownNormalMiss := fun _ _ hs _ hh => E.analyticSource_diagonal_normal_avoid k hs hh
  finiteContacts := fun i j hij => (hij (Subsingleton.elim i j)).elim

/-- Extend untouched frame labels by precisely the supplied native
bank continuations, with a dependent cell count at each parent. -/
def stoppedContourParents {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource)
    (R : ∀ b k, CauchyPhysicalNativeCells (M b k)) :
    ∀ p : D8StoppedContourIndex ι, CauchyPhysicalNativeCells (d8StoppedContourSource E M p)
  | .inl (tip,k) => fromFrame (E tip) k
  | .inr (b,k) => R b k

/-- The checked turn cells, on the same chart and closed radial
interval as the named parent, retain their original count bound. -/
theorem exists_nativeTurn_refinementWithArcChartsAndLiteralParent
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hA : A.closedSource = D.Z '' (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ)))) :
    let d := C₁*ρ
    let a := d
    let e := 2*d
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ bank u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let L := cauchyCurveArclength w a e
    let γ := cauchyCurveArclengthParam ψ w a (d/2) S
    let v := cauchyCurveArclengthTangent w a (d/2) S
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    ∃ W : CauchyPhysicalNativeArcRefinement A,
      W.LiteralParent γ v κ L ∧ (W.cells.count : ℝ) ≤ d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi K S+1 := by
  intro d a e ψ w L γ v κ
  obtain ⟨hN,⟨N⟩⟩ := D.nativeTurn_shortSources bank hρ hc hC hSmall hdlo hdhi hCap
  let RT := D.regular_lensTurn bank hρ hc hC hSmall hdlo hdhi hCap
  have hCarrier : γ '' Icc 0 L = A.closedSource := by
    rw [hA,← Set.image_comp]
    exact RT.arclengthParam_image
  exact ⟨fromNativeShortWithArcCharts N hCarrier,nativeShort_literalParent N hCarrier,hN⟩

theorem exists_nativeTurn_refinementWithArcCharts
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hA : A.closedSource = D.Z '' (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ)))) :
    ∃ W : CauchyPhysicalNativeArcRefinement A, (W.cells.count : ℝ) ≤
      d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi K S+1 := by
  obtain ⟨W,_,hW⟩ := exists_nativeTurn_refinementWithArcChartsAndLiteralParent D bank hρ hc hC hSmall hdlo hdhi hCap hA
  exact ⟨W,hW⟩

theorem exists_nativeParallel_refinementWithArcChartsAndLiteralParent
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hA : A.closedSource = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) stop)) :
    let d := C₁*ρ
    let a := 2*d
    let e := stop
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ bank u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let L := cauchyCurveArclength w a e
    let γ := cauchyCurveArclengthParam ψ w a (d/2) S
    let v := cauchyCurveArclengthTangent w a (d/2) S
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    ∃ W : CauchyPhysicalNativeArcRefinement A,
      W.LiteralParent γ v κ L ∧ (W.cells.count : ℝ) ≤ (S/2+(d8LensTurnSpeedCap dlo*S)*d8LensSubdivisionRadiusWeight dlo dhi K S)/(C₁*ρ) := by
  intro d a e ψ w L γ v κ
  obtain ⟨hN,⟨N⟩⟩ := D.nativeParallel_shortSources bank hρ hc hC hSmall hdlo hdhi hStop hS
  let RP := D.regular_lensParallel bank hρ hc hC hSmall hdlo hdhi hStop hS
  have hCarrier : γ '' Icc 0 L = A.closedSource := by
    rw [hA,← Set.image_comp]
    refine RP.arclengthParam_image.trans (Set.image_congr ?_)
    intro t ht
    exact congrArg D.Z (lensTransition_right_value_D ρ c₁ C₁ t bank hρ hc hC hSmall ht.1).1
  exact ⟨fromNativeShortWithArcCharts N hCarrier,nativeShort_literalParent N hCarrier,hN⟩

theorem exists_nativeParallel_refinementWithArcCharts
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hA : A.closedSource = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) stop)) :
    ∃ W : CauchyPhysicalNativeArcRefinement A, (W.cells.count : ℝ) ≤
      (S/2+(d8LensTurnSpeedCap dlo*S)*d8LensSubdivisionRadiusWeight dlo dhi K S)/(C₁*ρ) := by
  obtain ⟨W,_,hW⟩ := exists_nativeParallel_refinementWithArcChartsAndLiteralParent D bank hρ hc hC hSmall hdlo hdhi hStop hS hA
  exact ⟨W,hW⟩


theorem exists_nativeTurn_refinement
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hA : A.closedSource = D.Z '' (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ)))) :
    ∃ W : CauchyPhysicalNativeCells A, (W.count : ℝ) ≤
      d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi K S+1 := by
  obtain ⟨T,hT⟩ := exists_nativeTurn_refinementWithArcCharts D bank hρ hc hC hSmall hdlo hdhi hCap hA
  exact ⟨T.cells,hT⟩

theorem exists_nativeParallel_refinement
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hA : A.closedSource = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) stop)) :
    ∃ W : CauchyPhysicalNativeCells A, (W.count : ℝ) ≤
      (S/2+(d8LensTurnSpeedCap dlo*S)*d8LensSubdivisionRadiusWeight dlo dhi K S)/(C₁*ρ) := by
  obtain ⟨T,hT⟩ := exists_nativeParallel_refinementWithArcCharts D bank hρ hc hC hSmall hdlo hdhi hStop hS hA
  exact ⟨T.cells,hT⟩

end CauchyPhysicalNativeCells
end Nuttall.DeficitI
