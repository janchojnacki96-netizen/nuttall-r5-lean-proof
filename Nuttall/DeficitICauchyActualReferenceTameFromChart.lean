import Nuttall.DeficitICauchyActualReferenceWindowJets
import Nuttall.DeficitICauchyActualJoinedReferenceTame

/-! The physical lower endpoint (increasing inward) has an actual tame
joined pair on its fixed-width reference window. No arbitrary old or
central jets remain in this interface. A physical upper endpoint has
the opposite inward height coordinate; this result does not identify
an upper pair without its separate reflection witness. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Insert the literal two chart banks and the central zero graph into
the tame-pair theorem at the very same fixed guard. All three required
jets are supplied by the actual chart, not by extension data. -/
theorem d8ActualJoinedReference_tamePair_of_chart
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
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
    0 < w ∧ l < a ∧ a+w < r ∧ 0 < α ∧
      (∀ y ∈ Icc l r, (2*α)*ρ ≤ P y-M y ∧ P y-M y ≤ (2*β)*ρ ∧
        |deriv P y| ≤ BP ∧ |deriv M y| ≤ BP ∧
        |deriv (deriv P) y| ≤ KP ∧ |deriv (deriv M) y| ≤ KP) := by
  intro w y₀ l a r α β B K BP KP xP xM P M
  have G := d8ActualReference_windowJetData D hχ hρ
  exact d8ActualJoinedReference_tamePair
    (χD := deriv χ) (xPD := deriv xP) (xMD := deriv xM)
    (χDD := deriv (deriv χ)) (xPDD := deriv (deriv xP)) (xMDD := deriv (deriv xM))
    D hχ hρ hR (div_nonneg q.U_pos.le q.m_pos.le)
    (fun y hy _ => ⟨(G y hy).1,(G y hy).2.1⟩)
    (fun y hy _ => ⟨(G y hy).2.2.1,(G y hy).2.2.2.1⟩)
    (fun y hy _ => (G y hy).2.2.2.2)

end Nuttall.DeficitI
