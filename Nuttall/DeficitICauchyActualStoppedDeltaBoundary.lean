import Nuttall.DeficitICauchyActualStoppedDelta
import Nuttall.DeficitICauchyActualNativeVerticalDeltaMeasurable

/-! Assemble the checked numerical alternatives and strong
measurability for one and the same literal stopped jump matrix.
No numerical estimate or notion of physical branch is changed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory CurvedRoot LowerEndpointGraph
open OuterLog PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 1300000 in
/-- All actual finite cells keep their native arclength domains.
The two unbounded cells use the already verified shift s+ρ. -/
theorem d8ActualStoppedDelta_aestronglyMeasurable
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    {Xr L η B G : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hu : 0 < u) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
    let Δ := d8ActualStoppedDelta E N R circle chartUpper q a b u h r lam d ε ρ χ
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point s))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) →
    (∀ tip j : Bool, AEStronglyMeasurable
      (fun s : ℝ => d8ActualMellinLipDelta q a b u h r lam d ε χ
        (((E tip).analyticSource (.inr (some j))).point s))
      (volume.restrict ((E tip).analyticSource (.inr (some j))).support)) →
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,j))).count),
      let I : D8StoppedArcIndex E N R := ⟨.inr (bank,j),k⟩
      AEStronglyMeasurable (fun s : ℝ => d8ActualMellinLipDelta q a b u h r lam d ε χ ((A I).point s))
        (volume.restrict (A I).support)) →
    ∀ i : D8StoppedArcIndex E N R,
      AEStronglyMeasurable (Δ i) (volume.restrict (A i).support) := by
  intro A φ Δ hCircle hColl hCont i
  rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩
  · rcases piece with j|(_|j)
    · exact hCircle tip j
    · exact d8ActualNativeVerticalDelta_aestronglyMeasurable E N R tip
        (h:=h) (T:=r) (lam:=lam) (ε:=ε) (q:=(q:ℝ)) HS hu hρ hd hda
    · exact hColl tip j
  · exact hCont bank j k

set_option maxHeartbeats 1600000 in
/-- The two fields consumed by native D9 are now literally for one Δ.
The finite-cell analytic measurements and the original physical
pointwise bounds are inputs, not consequences of this dispatch. -/
theorem d8ActualStoppedDelta_boundary_meas_and_cases
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (aL aV Ac BL BV : ℝ)
    {Xr L η B G : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hu : 0 < u) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
    let Δ := d8ActualStoppedDelta E N R circle chartUpper q a b u h r lam d ε ρ χ
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point s))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) →
    (∀ tip j : Bool, AEStronglyMeasurable
      (fun s : ℝ => d8ActualMellinLipDelta q a b u h r lam d ε χ
        (((E tip).analyticSource (.inr (some j))).point s))
      (volume.restrict ((E tip).analyticSource (.inr (some j))).support)) →
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,j))).count),
      let I : D8StoppedArcIndex E N R := ⟨.inr (bank,j),k⟩
      AEStronglyMeasurable (fun s : ℝ => d8ActualMellinLipDelta q a b u h r lam d ε χ ((A I).point s))
        (volume.restrict (A I).support)) →
    (∀ tip : Bool, ∀ j : Fin 24, ∀ᵐ s ∂volume.restrict ((E tip).support (.inl j)),
      ‖actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
        ((E tip).point (.inl j) s)‖ ≤ Ac/((q:ℝ)*ρ^2)) →
    (∀ tip : Bool, ∀ t ∈ Ioi ρ,
      let σ := physicalMellinBankSign tip
      ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
          a b u h r lam ε σ d (q:ℝ) t‖ ≤
        (BV/Real.sqrt ρ)*Real.exp (-((q:ℝ)*aV*ρ^(3/2:ℝ)))) →
    (∀ tip j : Bool,
      ∀ᵐ s ∂volume.restrict (((E tip).analyticSource (.inr (some j))).support),
        ‖d8ActualMellinLipDelta q a b u h r lam d ε χ
          (((E tip).analyticSource (.inr (some j))).point s)‖ ≤
          (BL/Real.sqrt ρ)*Real.exp (-((q:ℝ)*aL*ρ^(3/2:ℝ)))) →
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,j))).count),
      let I : D8StoppedArcIndex E N R := ⟨.inr (bank,j),k⟩
      ∀ᵐ s ∂volume.restrict (A I).support,
        ‖d8ActualMellinLipDelta q a b u h r lam d ε χ ((A I).point s)‖ ≤
          (BL/Real.sqrt ρ)*Real.exp (-((q:ℝ)*aL*ρ^(3/2:ℝ)))) →

    (∀ i : D8StoppedArcIndex E N R, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds (q:ℝ) ρ aL aV Ac Ac BL BV ‖Δ i s‖) ∧
    (∀ i : D8StoppedArcIndex E N R,
      AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) := by
  intro A φ Δ hCircleM hCollM hContM hCircle hV hColl hCont
  exact ⟨d8ActualStoppedDelta_cases E N R circle chartUpper q a b u h r lam d ε ρ χ
      aL aV Ac BL BV hCircle hV hColl hCont,
    d8ActualStoppedDelta_aestronglyMeasurable E N R circle chartUpper q a b u h r lam d ε ρ χ
      HS hu hρ hd hda hCircleM hCollM hContM⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_aestronglyMeasurable
#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_boundary_meas_and_cases
