import Nuttall.DeficitIAiryActualCircleDelta
import Nuttall.DeficitIAiryActualLowerCirclePReflection
import Nuttall.DeficitICauchyCircleRayGeometry
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix

/-! Measured literal actual circle jump field. Regular-angle data still
has to come from the same physical contour and chart. No H L² property
or normal-limit theorem is claimed at its omitted finite nodes. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.OuterLog Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open scoped ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Measurability and the actual D7 a.e. cap on the full turn of one
physical circle. The exception set must be finite (e.g. the actual
junctions). At good angles the paired record is a certificate for
one fixed physical P/N family, not a selection defining the jump.
The angular measure has the exact arclength weight ρ. -/
theorem actual_d7_circle_delta_arclength_measurable_bound
    {q ρ κ ε c K W M a b d Xr L δ Kmax MTube : ℝ} {χ : ℝ→ℝ}
    {chart φ : ℂ→ℂ}
    (lower ccw : Bool) (B : D7CircleBudget q ρ κ ε c K W M)
    (hd : 0<d)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (bad : Set ℝ) (hbad : bad.Finite) :
    let turn := Ico (0:ℝ) (2*Real.pi)
    let good := turn \ bad
    let μ : Measure ℝ := ENNReal.ofReal ρ • (volume.restrict turn)
    let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
    let PU := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    let Δ := fun θ : ℝ => actualD7CircleDelta q ρ a b d χ chart φ lower ccw (γ θ)
    (∀ θ∈good,
      let v := γ θ
      let w := if lower then conj v else v
      v∉curvedCut b χ ∧ ContinuousAt PU w ∧
        ∃ T : D7CircleTrace q ρ κ ε c K W M,
          T.Nu=actualD7OuterUnit a b d χ (deriv χ) w ∧
          T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) ∧
          d7CircleUpper T=PU w ∧ T.Pl=lowerParametrixReflection PU (conj w)) →
    AEMeasurable Δ μ ∧
      ∀ᵐ θ ∂μ, ‖Δ θ‖≤2*(d7CircleConstant c K W M/(q*ρ^2)) := by
  classical
  intro turn good μ γ PU Δ hReg
  let P := if lower then lowerParametrixReflection PU else PU
  let J := actualD7CircleMatchingMatrix q ρ a b d χ chart φ lower
  let Δ₀ := actualD7CircleDelta q ρ a b d χ chart φ lower ccw
  have hγ (θ : ℝ) : ContinuousAt γ θ := by
    have hc := (hasDerivAt_circleMap (0:ℂ) ρ θ).continuousAt
    cases lower
    · simpa only [γ,Bool.false_eq_true,ite_false,cauchyD8UpperCircle,cauchyCirclePoint] using
        (continuousAt_const.add (continuousAt_const.mul hc) :
          ContinuousAt (fun t => cauchyD8CircleCenter a b+Complex.I*circleMap 0 ρ t) θ)
    · simpa only [γ,ite_true,cauchyD8LowerCircle,cauchyCirclePoint] using
        (continuousAt_const.add (continuousAt_const.mul hc) :
          ContinuousAt (fun t => cauchyD8CircleCenter a (-b)+(-Complex.I)*circleMap 0 ρ t) θ)
  have hPoint (θ : ℝ) (hθ : θ∈good) :
      ContinuousAt Δ θ ∧ ‖Δ θ‖≤2*(d7CircleConstant c K W M/(q*ρ^2)) := by
    let v := γ θ
    let w := if lower then conj v else v
    obtain ⟨hOff,hPU,T,hNu,hNl,hPu,hPl⟩ := hReg θ hθ
    have hPair : (if lower then conj w else w)=v := by
      cases lower <;> simp [w,Complex.conj_conj]
    have hMatch := actual_d7_circle_matchingMatrix_eq_paired (w:=w) T lower hNu hNl hPu hPl
    rw [hPair] at hMatch
    have hEq := actual_d7_circle_delta_eq_paired (w:=w) T lower ccw hNu hNl hPu hPl
    rw [hPair] at hEq
    have hP : ContinuousAt P v := by
      cases lower
      · simpa only [P,w,Bool.false_eq_true,ite_false] using hPU
      · have H := (actualD7LowerCircleValue_continuousAt_of_upper T B hPl hPU).1
        simpa only [P,w,ite_true,Complex.conj_conj] using H
    have hN : ContinuousAt (physicalMellinOuterModelInv a b d χ) v :=
      (actual_mellin_outerModelInv_continuousAt_off_cut (w:=v) hd B.hρ.le HT HS hOff).1
    have hJ : ContinuousAt J v := by
      have H := hP.mul hN
      change ContinuousAt (fun z => P z*physicalMellinOuterModelInv a b d χ z) v at H
      exact H
    have hUnit : IsUnit (J v) := by
      change IsUnit (actualD7CircleMatchingMatrix q ρ a b d χ chart φ lower v)
      rw [hMatch]
      exact d7CircleMatching_isUnit T B lower
    have hdet : (J v).det≠0 := ((Matrix.isUnit_iff_isUnit_det (J v)).1 hUnit).ne_zero
    have hJinv : ContinuousAt (fun z => (J z)⁻¹) v :=
      (physical_matrix_inverse_continuousAt hdet).tendsto.comp hJ.tendsto
    have hD : ContinuousAt Δ₀ v := by
      cases ccw
      · change ContinuousAt (fun z => J z-1) v
        exact hJ.sub continuousAt_const
      · change ContinuousAt (fun z => (J z)⁻¹-1) v
        exact hJinv.sub continuousAt_const
    refine ⟨hD.tendsto.comp (hγ θ).tendsto,?_⟩
    change ‖actualD7CircleDelta q ρ a b d χ chart φ lower ccw v‖≤_
    rw [hEq]
    exact d7_circle_jump_bound T B lower ccw
  have hGoodMeas : MeasurableSet good := measurableSet_Ico.diff hbad.measurableSet
  have hOn : ContinuousOn Δ good := fun θ hθ => (hPoint θ hθ).1.continuousWithinAt
  have hGoodBase : ∀ᵐ θ ∂volume.restrict turn, θ∈good := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico :
      MeasurableSet (Ico (0:ℝ) (2*Real.pi))),hbad.countable.ae_notMem (volume.restrict turn)]
        with θ ht hb
    exact ⟨ht,hb⟩
  have hGoodAE : ∀ᵐ θ ∂μ, θ∈good := ae_smul_measure hGoodBase (ENNReal.ofReal ρ)
  refine ⟨?_,hGoodAE.mono (fun θ hθ => (hPoint θ hθ).2)⟩
  have hm : Measurable (good.piecewise Δ (fun _ => (0:Mat))) :=
    hOn.measurable_piecewise continuousOn_const hGoodMeas
  have hEqAE : good.piecewise Δ (fun _ => (0:Mat)) =ᵐ[μ] Δ := by
    filter_upwards [hGoodAE] with θ hθ
    simp [Set.piecewise,hθ]
  exact hm.aemeasurable.congr hEqAE

end

#print axioms Nuttall.DeficitI.actual_d7_circle_delta_arclength_measurable_bound

end Nuttall.DeficitI
