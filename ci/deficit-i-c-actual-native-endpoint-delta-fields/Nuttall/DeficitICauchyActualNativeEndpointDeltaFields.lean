import Nuttall.DeficitICauchyActualNativeEndpointDelta
import Nuttall.DeficitICauchyActualNativeLipDeltaContinuous

/-! Combine the two actual native endpoint requirements, without
choosing the endpoint chart or rebuilding its physical support.
The same model receipt supplies the B43 bound and the regularity
domain for the literal D8 jump field. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open CurvedRoot RightStripBoundary LensCommonCollar
open LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open OuterLog PhysicalCutClearance OuterPhysicalPrefactor
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 1200000 in
theorem d8ActualNativeEndpointDelta_physical_fields_of_same_modelSupport
    {C E X d ρ δ Kmax L M rExit η B G : ℝ} {p : PhaseParameterVector}
    (Q : Scales) (n m : ℕ) (j : Bool) (Z : ℂ → ℂ) (A : CauchyAnalyticSource)
    (hE : 0 ≤ E) (hp : p∈saddleParamDomain C E)
    (hρ : 0 < ρ) (hd : 0 < d) (hDegree : (n:ℝ)*(p 5)=(m:ℝ)) :
    let χ := supportCut p X
    let P := modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j
    let c := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let Δ := d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    (∀ {U V W : Set ℂ},
      SzegoLocalTubeData (p 0) (p 1) X L η B G χ (deriv χ) (weightLog d) U V W →
      (∀ l∈P, let w := Z l
        w∈T ∧ w∉curvedCut (p 1) χ ∧
        ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w
          (physicalSupportPhase p X w)‖ ≤
          (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
            Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))) →
      (∀ᵐ s ∂volume.restrict A.support, A.point s ∈ Z '' P) →
      AEStronglyMeasurable (fun s => Δ (A.point s)) (volume.restrict A.support) ∧
      (∀ᵐ s ∂volume.restrict A.support,
        A.point s ∈ T \ curvedCut (p 1) χ ∧
        ‖Δ (A.point s)‖ ≤ (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ))))) := by
  intro χ P c Δ T HT U V W HS hPhys hSource
  have hP := (saddleParamDomain_inputs hE hp).1
  have hR := d8ActualNativeEndpointDelta_receipt_of_modelSupport (p:=p) (X:=X)
    (d:=d) (ρ:=ρ) (δ:=δ) (Kmax:=Kmax) (L:=L) (M:=M) (rExit:=rExit)
    Q n j Z A hPhys hSource
  exact ⟨d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube (R:=p 4) (ε:=p 6)
      hP.u_pos hP.h_pos hd hρ.le hP.a_eq hP.b_sq hDegree HT HS A (hR.mono (fun _ h => h.1)),hR⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualNativeEndpointDelta_physical_fields_of_same_modelSupport
