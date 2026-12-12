import Nuttall.DeficitICauchyActualNativeLipModelSupport
import Nuttall.DeficitICauchyActualNativeLipDeltaContinuous
import Nuttall.DeficitILensCentralDamping

/-! The actual middle cell keeps its physical point, actual
joined carrier, and literal B43 Δ through geometry, norm and
strong measurability. No new damping estimate is proved here. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open TruncatedDeformation CurvedRoot LensHorizontalOverlap LensCentralDamping
open RightStripBoundary RightStripGlobalGraphEnds
open OuterLog PhysicalCutClearance OuterPhysicalPrefactor
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem d8ActualNativeMiddleDelta_physical_fields_of_same_joined
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : D8StoppedArcRefinement N) (bank : Bool) (j : Option Bool)
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
    {gL g gU : ℝ → ℝ} {l rL u₀ u₁ : ℝ}
    (J : D8LipMiddleData gL g gU l rL u₀ u₁)
    (H : D8StoppedLipLabelCarriers (N bank) ZL ZU ρ c₁ C₁ stopL stopU jL jU gL g gU l rL u₀ u₁)
    (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inr j))).count)
    {C E₀ X d δ Kmax L M cM η B G : ℝ} {p : PhaseParameterVector}
    (n m : ℕ) (hE : 0 ≤ E₀) (hp : p∈saddleParamDomain C E₀)
    (hρ : 0 < ρ) (hd : 0 < d) (hDegree : (n:ℝ)*(p 5)=(m:ℝ)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
      ⟨.inr (bank,.inr j),k⟩
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
    let Δ := d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    let P := graphPoint (d8LipMiddleAbscissa rL u₀ gL g gU) '' Icc l u₁
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    (∀ {U V W : Set ℂ},
      SzegoLocalTubeData (p 0) (p 1) X L η B G χ (deriv χ) (weightLog d) U V W →
      (∀ w∈P, w ∈ T \ curvedCut (p 1) χ) →
      (∀ w∈P, ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w (Φ w)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*cM*ρ^(3/2:ℝ)))) →
      AEStronglyMeasurable (fun s => Δ (A.point s)) (volume.restrict A.support) ∧
      (∀ᵐ s ∂volume.restrict A.support,
        A.point s ∈ T \ curvedCut (p 1) χ ∧
        ‖Δ (A.point s)‖ ≤ (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
          Real.exp (-((n:ℝ)*cM*ρ^(3/2:ℝ))))) := by
  intro A χ Φ Δ T P HT U V W HS hAdm hNorm
  have DP := (saddleParamDomain_inputs hE hp).1
  have hSource : ∀ᵐ s ∂volume.restrict A.support, A.point s ∈ P :=
    d8StoppedArc_middle_native_point_in_joined E R bank j J H k
  have hA : ∀ᵐ s ∂volume.restrict A.support, A.point s ∈ T \ curvedCut (p 1) χ :=
    hSource.mono (fun _ hs => hAdm _ hs)
  refine ⟨d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube (R:=p 4) (ε:=p 6)
    DP.u_pos DP.h_pos hd hρ.le DP.a_eq DP.b_sq hDegree HT HS A hA,?_⟩
  exact hSource.mono (fun _ hs => ⟨hAdm _ hs,hNorm _ hs⟩)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualNativeMiddleDelta_physical_fields_of_same_joined
