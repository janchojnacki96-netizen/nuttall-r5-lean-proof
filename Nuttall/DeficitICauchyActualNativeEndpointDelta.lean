import Nuttall.DeficitICauchyActualNativeLipModelSupport
import Nuttall.DeficitICauchyActualNativeOuterLipJump
import Nuttall.DeficitILensEndpointPhysicalSupport

/-! Move the actual endpoint norm and tube receipt to the actual
native sources, without choosing any first exit, frame or phase. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open CurvedRoot RightStripBoundary LensCommonCollar
open LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open PhysicalCutClearance OuterPhysicalPrefactor
open scoped Matrix.Norms.Operator

set_option autoImplicit false

/-- A physical receipt on the same model support supplies both
the true tube admission and the bound on the literal D8 field.
Its phase is definitionally the phase selected from the same p. -/
theorem d8ActualNativeEndpointDelta_receipt_of_modelSupport
    {p : PhaseParameterVector} {X d ρ δ Kmax L M rExit : ℝ}
    (Q : Scales) (n : ℕ) (j : Bool) (Z : ℂ → ℂ) (A : CauchyAnalyticSource) :
    let χ := supportCut p X
    let P := modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j
    let c := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    (∀ l∈P, let w := Z l
      w∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) ∧ w∉curvedCut (p 1) χ ∧
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w
        (physicalSupportPhase p X w)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))) →
    (∀ᵐ s ∂volume.restrict A.support, A.point s ∈ Z '' P) →
    ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ physicalCutTube (curvedCut (p 1) χ) (M*ρ) \ curvedCut (p 1) χ ∧
      ‖d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ (A.point s)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ))) := by
  intro χ P c hPhys hSrc
  filter_upwards [hSrc] with s hs
  obtain ⟨l,hl,hEq⟩ := hs
  rw [←hEq]
  obtain ⟨hTube,hOff,hBound⟩ := hPhys l hl
  exact ⟨⟨hTube,hOff⟩,hBound⟩

/-- The collar always uses the rExit returned by the same
physical support receipt and frame constructor. -/
theorem d8ActualNativeCollarDelta_receipt
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource} (R : D8StoppedArcRefinement N)
    {p : PhaseParameterVector} {X d ρ δ Kmax L M rExit : ℝ}
    (Q : Scales) (n : ℕ) (tip j : Bool) (Z : ℂ → ℂ)
    (hRay : ∀ t, (E tip).chart.point j t=Z (lensRay j t))
    (hStart : ((E tip).collar j).start=rExit)
    (hStop : ((E tip).collar j).stop=Q.C₁*ρ)
    (k : Fin (d8StoppedArcParents E N R (.inl (tip,.inr (some j)))).count) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      ⟨.inl (tip,.inr (some j)),k⟩
    let χ := supportCut p X
    let P := modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j
    let c := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    (∀ l∈P, let w := Z l
      w∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) ∧ w∉curvedCut (p 1) χ ∧
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w
        (physicalSupportPhase p X w)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))) →
    ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ physicalCutTube (curvedCut (p 1) χ) (M*ρ) \ curvedCut (p 1) χ ∧
      ‖d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ (A.point s)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ))) := by
  intro A χ P c hPhys
  exact d8ActualNativeEndpointDelta_receipt_of_modelSupport
    (p:=p) (X:=X) (d:=d) (ρ:=ρ) (δ:=δ) (Kmax:=Kmax) (L:=L) (M:=M) (rExit:=rExit)
    Q n j Z A hPhys
    (d8StoppedArc_collar_native_point_in_modelSupport E R tip j hRay hStart hStop k)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualNativeEndpointDelta_receipt_of_modelSupport
#print axioms Nuttall.DeficitI.d8ActualNativeCollarDelta_receipt
