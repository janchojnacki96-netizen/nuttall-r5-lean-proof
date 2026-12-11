import Nuttall.DeficitICauchyActualUpperArclengthCrossPair
import Nuttall.DeficitICauchyActualUpperRegularGraph
import Nuttall.DeficitICauchyActualRowToPaddedArclength

/-! The two actual upper-window cross rows in the common padded D8
interface. The source orientation is upward in original height. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- The norm bounds of the checked weighted cross pair carry over to
the two original upward-arclength rows without any loss. Both
source coefficients are literally +1 on the physical upper banks. -/
theorem d8ActualUpper_paddedCrossPair
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let y₁ := (Zr (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let χr := fun u => χ (-u)
    let xP := fun u => d8ActualOldHorizontalBank q Z true true ρ (-u)
    let xM := fun u => d8ActualOldHorizontalBank q Z true false ρ (-u)
    let Pr := joinedPhysical l r a w ρ true χr xP
    let Mr := joinedPhysical l r a w ρ false χr xM
    let P := fun y => Pr (-y)
    let M := fun y => Mr (-y)
    let vP := fun u => ((deriv P u : ℝ) : ℂ)+Complex.I
    let vM := fun u => ((deriv M u : ℝ) : ℂ)+Complex.I
    let LP := cauchyCurveArclength vP (-r) (-l)
    let LM := cauchyCurveArclength vM (-r) (-l)
    let zP := cauchyCurveArclengthParam (graphPoint P) vP (-r) (-y₁) (-y₀)
    let zM := cauchyCurveArclengthParam (graphPoint M) vM (-r) (-y₁) (-y₀)
    let uP := cauchyCurveArclengthTangent vP (-r) (-y₁) (-y₀)
    let uM := cauchyCurveArclengthTangent vM (-r) (-y₁) (-y₀)
    let c₀ := (2*α)/(1+BP^2)
    let AP := (2*β)*(2+(2*(BP*(2*β))^2+1)/(c₀^2))
    let cap := Real.sqrt (BP+1) *
      (AP*‖(1 : ℂ)‖+‖cauchyArcCauchyScale 1‖*(KP+(BP+1)*KP/2)*(r-l))
    ∃ TMP TPM : CauchyArcOp,
      ‖TMP‖ ≤ cap ∧ ‖TPM‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LM) zP zM uM 1 TMP ∧
      CauchyEndpointBlockRep (Icc 0 LM) (Icc 0 LP) zM zP uP 1 TPM := by
  intro Zr w y₀ y₁ l a r α β B K BP KP χr xP xM Pr Mr P M vP vM LP LM zP zM uP uM c₀ AP cap
  have HP : CauchyRegularCurveData (graphPoint P) vP
      (fun u => ((deriv (deriv P) u : ℝ) : ℂ)) (-y₁) (-r) (-l) (-y₀) 1 KP (BP+1) :=
    d8ActualUpper_regularGraph D hχ hρ hR true
  have HM : CauchyRegularCurveData (graphPoint M) vM
      (fun u => ((deriv (deriv M) u : ℝ) : ℂ)) (-y₁) (-r) (-l) (-y₀) 1 KP (BP+1) :=
    d8ActualUpper_regularGraph D hχ hρ hR false
  obtain ⟨TMP,TPM,hMP,hPM,hMPRow,hPMRow⟩ :=
    d8ActualUpper_arclengthCrossPair D hχ hρ hR
  obtain ⟨QMP,QMPnorm,QMProw⟩ := cauchyPhysicalRow_toPaddedArclength HM HP 1 TMP hMPRow
  obtain ⟨QPM,QPMnorm,QPMrow⟩ := cauchyPhysicalRow_toPaddedArclength HP HM 1 TPM hPMRow
  exact ⟨QMP,QPM,QMPnorm.trans hMP,QPMnorm.trans hPM,QMProw,QPMrow⟩

end Nuttall.DeficitI
