import Nuttall.DeficitICauchyActualReferenceArclengthCrossPair
import Nuttall.DeficitICauchyActualReferenceRegularGraph
import Nuttall.DeficitICauchyActualRowToPaddedArclength

/-! The two actual lower-window cross rows in the common padded D8
interface. All three inputs use the same actual chart and window. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- The norm bounds of the checked weighted cross pair carry over to
the two literal original-arclength rows without any loss. σP and σM
likewise remain attached to their respective original source banks. -/
theorem d8ActualReference_paddedCrossPair
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R)
    (σP σM : ℂ) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let y₁ := (Z (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let xP := d8ActualOldHorizontalBank q Z false true ρ
    let xM := d8ActualOldHorizontalBank q Z false false ρ
    let P := joinedPhysical l r a w ρ true χ xP
    let M := joinedPhysical l r a w ρ false χ xM
    let vP := fun u => ((deriv P u : ℝ) : ℂ)+Complex.I
    let vM := fun u => ((deriv M u : ℝ) : ℂ)+Complex.I
    let LP := cauchyCurveArclength vP l r
    let LM := cauchyCurveArclength vM l r
    let zP := cauchyCurveArclengthParam (graphPoint P) vP l y₀ y₁
    let zM := cauchyCurveArclengthParam (graphPoint M) vM l y₀ y₁
    let uP := cauchyCurveArclengthTangent vP l y₀ y₁
    let uM := cauchyCurveArclengthTangent vM l y₀ y₁
    let c₀ := (2*α)/(1+BP^2)
    let AP := (2*β)*(2+(2*(BP*(2*β))^2+1)/(c₀^2))
    let cap (σ : ℂ) := Real.sqrt (BP+1) *
      (AP*‖σ‖+‖cauchyArcCauchyScale σ‖*(KP+(BP+1)*KP/2)*(r-l))
    ∃ TMP TPM : CauchyArcOp,
      ‖TMP‖ ≤ cap σM ∧ ‖TPM‖ ≤ cap σP ∧
      CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LM) zP zM uM σM TMP ∧
      CauchyEndpointBlockRep (Icc 0 LM) (Icc 0 LP) zM zP uP σP TPM := by
  intro w y₀ y₁ l a r α β B K BP KP xP xM P M vP vM LP LM zP zM uP uM c₀ AP cap
  have HP : CauchyRegularCurveData (graphPoint P) vP
      (fun u => ((deriv (deriv P) u : ℝ) : ℂ)) y₀ l r y₁ 1 KP (BP+1) :=
    d8ActualReference_regularGraph D hχ hρ hR true
  have HM : CauchyRegularCurveData (graphPoint M) vM
      (fun u => ((deriv (deriv M) u : ℝ) : ℂ)) y₀ l r y₁ 1 KP (BP+1) :=
    d8ActualReference_regularGraph D hχ hρ hR false
  obtain ⟨TMP,TPM,hMP,hPM,hMPRow,hPMRow⟩ :=
    d8ActualReference_arclengthCrossPair D hχ hρ hR σP σM
  obtain ⟨QMP,QMPnorm,QMProw⟩ := cauchyPhysicalRow_toPaddedArclength HM HP σM TMP hMPRow
  obtain ⟨QPM,QPMnorm,QPMrow⟩ := cauchyPhysicalRow_toPaddedArclength HP HM σP TPM hPMRow
  exact ⟨QMP,QPM,QMPnorm.trans hMP,QPMnorm.trans hPM,QMProw,QPMrow⟩

end Nuttall.DeficitI
