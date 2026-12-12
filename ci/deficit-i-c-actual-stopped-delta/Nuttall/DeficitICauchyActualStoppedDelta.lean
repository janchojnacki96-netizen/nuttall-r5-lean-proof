import Nuttall.DeficitICauchyActualNativeOuterLipJump
import Nuttall.DeficitIAiryActualCircleDelta
import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitIPhysicalVerticalOuterBound
import Nuttall.DeficitIMellinActualRayFourBankTrace
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitID9QuantitativeGate

/-! Literal same-H jump matrix on the stopped native source.
Three proven shapes feed the four analytic bounds: circles have
two orientations; every already upward outer lip has one shear;
and vertical rays use the literal native s+ρ offset. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory CurvedRoot LowerEndpointGraph
open OuterLog PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

def d8ActualStoppedDelta
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (i : D8StoppedArcIndex E N R) (s : ℝ) : D8JumpMatrix :=
  let w := (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R) i).point s
  let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
  match i.1 with
  | .inl (tip,.inl _) =>
      actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1)) w
  | .inl (tip,.inr none) =>
      let σ := physicalMellinBankSign tip
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h r lam ε σ d (q:ℝ) (s+ρ)
  | .inl (_,.inr (some _)) => d8ActualMellinLipDelta q a b u h r lam d ε χ w
  | .inr _ => d8ActualMellinLipDelta q a b u h r lam d ε χ w

set_option maxHeartbeats 1200000 in
/-- This dispatch only transports existing numerical receipts. The
same state, point and native support are used throughout; no
selection of a physical H or representation assumption is added. -/
theorem d8ActualStoppedDelta_cases
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (chartUpper : ℂ → ℂ)
    (q : ℕ) (a b u h r lam d ε ρ : ℝ) (χ : ℝ → ℝ)
    (aL aV Ac BL BV : ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let φ := fun z : ℂ => phaseWithRoot a u h r lam ε z (curvedRoot a b χ z)
    let Δ := d8ActualStoppedDelta E N R circle chartUpper q a b u h r lam d ε ρ χ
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
    ∀ i : D8StoppedArcIndex E N R, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds (q:ℝ) ρ aL aV Ac Ac BL BV ‖Δ i s‖ := by
  intro A φ Δ hC hV hColl hCont i
  rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩
  · rcases piece with j|(_|j)
    · change ∀ᵐ s ∂volume.restrict ((E tip).analyticSource (.inl j)).support,
        d9FourJumpBounds (q:ℝ) ρ aL aV Ac Ac BL BV
          ‖actualD7CircleDelta (q:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
            (((E tip).analyticSource (.inl j)).point s)‖
      rw [(E tip).analyticSource_support]
      have hS : ∀ᵐ s ∂volume.restrict ((E tip).support (.inl j)), s ∈ (E tip).support (.inl j) := by
        rw [← (E tip).analyticSource_support (.inl j)]
        exact ae_restrict_mem ((E tip).analyticSource (.inl j)).support_measurable
      filter_upwards [hC tip j,hS] with s hs hsS
      exact Or.inl (by simpa only [(E tip).analyticSource_point (.inl j) hsS] using hs)
    · change ∀ᵐ s ∂volume.restrict ((E tip).analyticSource (.inr none)).support,
        d9FourJumpBounds (q:ℝ) ρ aL aV Ac Ac BL BV
          ‖physicalVerticalDelta
            (verticalOuterModel a b (physicalMellinBankSign tip) χ (deriv χ) (weightLog d))
            (verticalOuterModelInv a b (physicalMellinBankSign tip) χ (deriv χ) (weightLog d))
            a b u h r lam ε (physicalMellinBankSign tip) d (q:ℝ) (s+ρ)‖
      rw [(E tip).analyticSource_support]
      change ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), _
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact Or.inr (Or.inr (Or.inr (hV tip (s+ρ) (by
        change ρ<s+ρ
        linarith only [show 0<s from hs]))))
    · filter_upwards [hColl tip j] with s hs
      exact Or.inr (Or.inr (Or.inl hs))
  · filter_upwards [hCont bank j k] with s hs
    exact Or.inr (Or.inr (Or.inl hs))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedDelta_cases
