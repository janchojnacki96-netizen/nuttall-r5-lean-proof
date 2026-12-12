import Nuttall.DeficitICauchyActualStoppedDeltaBoundary
import Nuttall.DeficitICauchyActualNativeLipDeltaContinuous

/-! The actual finite lips are strongly measurable from their
geometric admission to the same Mellin tube off K, not a new
per-arc analytic regularity assumption. Circles keep D7's field. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory CurvedRoot LowerEndpointGraph
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix

set_option autoImplicit false

set_option maxHeartbeats 1100000 in
theorem d8ActualStoppedDelta_aestronglyMeasurable_of_physical_lip_admission
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q m : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    {Xr L η B G δ Kmax M : ℝ} {U V W : Set ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hu : 0 < u) (hh : 0 < h) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(m:ℝ)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
    let dom := physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ
    let Δ := d8ActualStoppedDelta E N R circle chartUpper q a b u h r lam d ε ρ χ
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point s))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) →
    (∀ tip j : Bool,
      let C := (E tip).analyticSource (.inr (some j))
      ∀ᵐ s ∂volume.restrict C.support, C.point s ∈ dom) →
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,j))).count),
      let I : D8StoppedArcIndex E N R := ⟨.inr (bank,j),k⟩
      ∀ᵐ s ∂volume.restrict (A I).support, (A I).point s ∈ dom) →
    ∀ i : D8StoppedArcIndex E N R,
      AEStronglyMeasurable (Δ i) (volume.restrict (A i).support) := by
  intro A φ dom Δ hCircle hColl hCont
  refine d8ActualStoppedDelta_aestronglyMeasurable E N R circle chartUpper q a b u h r lam d ε ρ χ
    HS hu hρ hd hda hCircle ?_ ?_
  · intro tip j
    exact d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube (R:=r) (ε:=ε)
      hu hh hd hρ.le ha hb₂ hDegree HT HS ((E tip).analyticSource (.inr (some j))) (hColl tip j)
  · intro bank j k I
    exact d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube (R:=r) (ε:=ε)
      hu hh hd hρ.le ha hb₂ hDegree HT HS (A I) (hCont bank j k)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_aestronglyMeasurable_of_physical_lip_admission
