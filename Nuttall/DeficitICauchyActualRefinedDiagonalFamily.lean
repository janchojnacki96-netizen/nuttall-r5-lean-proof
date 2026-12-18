import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyNativeFrameDiagonalRow
import Nuttall.DeficitICauchyNativeCellDiagonal

/-! Directed diagonal family on the same actual dependent native
cells; plus/minus are physical sides, so the target displacement and
source tangent both use the original parent sign. Existing frame
entries are retained exactly. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace Nuttall.DeficitI

abbrev D8StoppedArcRefinement {ι : Type*} (M : Bool → ι → CauchyAnalyticSource) :=
  ∀ right k, CauchyPhysicalNativeArcRefinement (M right k)

abbrev d8StoppedArcParents {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) :=
  CauchyPhysicalNativeCells.stoppedContourParents E M (fun right k => (R right k).cells)

abbrev D8StoppedArcIndex {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) :=
  CauchyPhysicalNativeCells.Index (d8StoppedArcParents E M R)

def d8StoppedArcDiagonal {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) (ε τ h : ℝ) :
    D8StoppedArcIndex E M R → CauchyArcOp
  | ⟨.inl (tip,k),_⟩ => (E tip).diagonal ε τ h k
  | ⟨.inr (right,p),k⟩ => ((R right p).chart k).normalOp (ε:ℂ) (ε*τ) h

def d8StoppedArcProjection {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) :
    D8StoppedArcIndex E M R → CauchyArcOp
  | ⟨.inl (tip,k),_⟩ => (E tip).projection k
  | ⟨.inr (right,p),_⟩ => cauchyArcL2Projection (R right p).length

theorem d8StoppedArcDiagonal_norm_le {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ε τ B : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1)
    (hFrame : ∀ tip, (E tip).cap ≤ B) (hB : 4 ≤ B) (h : ℝ) (i : D8StoppedArcIndex E M R) :
    ‖d8StoppedArcDiagonal E M R ε τ h i‖ ≤ B := by
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨right,p⟩
  · exact ((E tip).diagonal_norm_le hε hτ h p).trans (hFrame tip)
  · exact (CauchyLensEndpointAssemblyData.finiteDiagonal_norm_le ((R right p).chart k).shortData hε hτ h).trans hB

theorem d8StoppedArcDiagonal_strongLimit {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (ε τ : ℝ) (i : D8StoppedArcIndex E M R) (f : CauchyArcL2) :
    Tendsto (fun h => d8StoppedArcDiagonal E M R ε τ h i f) (𝓝[>] (0:ℝ))
      (𝓝 (d8StoppedArcDiagonal E M R ε τ 0 i f)) := by
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨right,p⟩
  · exact (E tip).diagonal_strongLimit ε τ p f
  · exact ((R right p).chart k).normalOp_strongLimit (ε:ℂ) (ε*τ) f

theorem d8StoppedArcDiagonal_jump {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (i : D8StoppedArcIndex E M R) :
    d8StoppedArcDiagonal E M R ε 1 0 i-d8StoppedArcDiagonal E M R ε (-1) 0 i =
      d8StoppedArcProjection E M R i := by
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨right,p⟩
  · exact (E tip).diagonal_jump hε p
  · exact CauchyLensEndpointAssemblyData.finiteDiagonal_jump ((R right p).chart k).shortData hε

theorem d8StoppedArcProjection_ae {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (i : D8StoppedArcIndex E M R) (f : CauchyArcL2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i
    (d8StoppedArcProjection E M R i f : ℝ → ℂ) =ᵐ[volume] A.support.indicator (f : ℝ → ℂ) := by
  intro A
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨right,p⟩
  · have hS : A.support = (E tip).support p := (E tip).analyticSource_support p
    rw [hS]
    rcases p with i|(_|j)
    · exact cauchyArcL2Projection_ae _ f
    · exact cauchyLpSupportProjection_ae measurableSet_Ioi f
    · exact cauchyArcL2Projection_ae _ f
  · have hS : A.support = Icc 0 (R right p).length := ((R right p).chart k).support
    rw [hS]
    exact cauchyArcL2Projection_ae _ f

theorem d8StoppedArcDiagonal_ae_physical {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ε τ h : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (hh : 0 < h)
    (i : D8StoppedArcIndex E M R) (f : CauchyArcL2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i
    (d8StoppedArcDiagonal E M R ε τ h i f : ℝ → ℂ) =ᵐ[volume] A.support.indicator
      (fun s => A.apply (ε:ℂ) f (A.point s+((((ε*τ)*h:ℝ):ℂ)*I)*A.tangent s)) := by
  intro A
  rcases i with ⟨p,k⟩
  rcases p with ⟨tip,p⟩|⟨right,p⟩
  · exact (E tip).diagonal_ae_actual_apply hε hτ hh p f
  · have hετ : ε*τ = 1 ∨ ε*τ = -1 := by
      rcases hε with rfl|rfl <;> rcases hτ with rfl|rfl <;> norm_num
    have H := ((R right p).chart k).normalOp_ae_physical hh (ε:ℂ) (ε*τ) hετ f
    filter_upwards [H] with s hs
    change (((R right p).chart k).normalOp (ε:ℂ) (ε*τ) h f : ℝ → ℂ) s = _
    rw [hs]
    apply congrArg (fun g : ℝ → ℂ => A.support.indicator g s)
    funext t
    exact A.normal_kernel_integral_eq_apply (ε:ℂ) f ((ε*τ)*h) t

end Nuttall.DeficitI
