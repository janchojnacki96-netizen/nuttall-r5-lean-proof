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
theorem exists_nativeTurn_refinementWithArcCharts
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hA : A.closedSource = D.Z '' (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ)))) :
    ∃ W : CauchyPhysicalNativeArcRefinement A, (W.cells.count : ℝ) ≤
      d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi K S+1 := by
  obtain ⟨hN,⟨N⟩⟩ := D.nativeTurn_shortSources bank hρ hc hC hSmall hdlo hdhi hCap
  let RT := D.regular_lensTurn bank hρ hc hC hSmall hdlo hdhi hCap
  refine ⟨fromNativeShortWithArcCharts N ?_,hN⟩
  rw [hA,← Set.image_comp]
  exact RT.arclengthParam_image

/-- The exact clipped parallel parent uses the same model as its
native radius subdivision, with no additional physical interval. -/
theorem exists_nativeParallel_refinementWithArcCharts
    {A₀ : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hA : A.closedSource = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) stop)) :
    ∃ W : CauchyPhysicalNativeArcRefinement A, (W.cells.count : ℝ) ≤
      (S/2+(d8LensTurnSpeedCap dlo*S)*d8LensSubdivisionRadiusWeight dlo dhi K S)/(C₁*ρ) := by
  obtain ⟨hN,⟨N⟩⟩ := D.nativeParallel_shortSources bank hρ hc hC hSmall hdlo hdhi hStop hS
  let RP := D.regular_lensParallel bank hρ hc hC hSmall hdlo hdhi hStop hS
  refine ⟨fromNativeShortWithArcCharts N ?_,hN⟩
  rw [hA,← Set.image_comp]
  refine RP.arclengthParam_image.trans (Set.image_congr ?_)
  intro t ht
  exact congrArg D.Z (lensTransition_right_value_D ρ c₁ C₁ t bank hρ hc hC hSmall ht.1).1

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
