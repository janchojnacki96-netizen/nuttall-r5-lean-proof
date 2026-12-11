import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyLensEndpointBlock

/-! Opposite physical joined graph banks on an explicitly common
guarded height domain. This only transports C's existing physical
separation to the two actual arclength coordinates. -/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- The two normalized actual finite arclength cross operators of the
opposite joined banks. The common guards, base graph, signed offset
bounds, and common height domain are those in
`joinedPhysical_euclidean_gap`; no such domain is presumed to exist
without the supplied geometric data. -/
theorem d8JoinedPhysical_opposite_crossOperators
    {Y : Set ℝ} {χ xP xM : ℝ → ℝ}
    {l r a w ρ k M ηP yP loP aP bP hiP BP KP ηM yM loM aM bM hiM BM KM : ℝ}
    {σ τ : ℂ}
    (hw : 0 < w) (hρ : 0 < ρ) (hk : 0 < k) (hM : 0 ≤ M)
    (hPlus : ∀ y ∈ Y, y < r ∨ y ≤ l → k ≤ xP y-χ y)
    (hMinus : ∀ y ∈ Y, y < r ∨ y ≤ l → k ≤ χ y-xM y)
    (hηP : ηP = 1 ∨ ηP = -1) (hηM : ηM = 1 ∨ ηM = -1)
    (hYP : MapsTo (fun t : ℝ => yP+ηP*t) (Icc aP bP) Y)
    (hYM : MapsTo (fun t : ℝ => yM+ηM*t) (Icc aM bM) Y)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let gP := joinedPhysical l r a w ρ true χ xP
    let gM := joinedPhysical l r a w ρ false χ xM
    (∀ y ∈ Y, ∀ z ∈ Y, |gM y-gM z| ≤ M*|y-z|) →
    CauchyRegularCurveData (d8GuardedGraphPoint gP ηP yP)
      (d8GuardedGraphVelocity gP ηP yP) (d8GuardedGraphAcceleration gP ηP yP)
      loP aP bP hiP 1 KP (BP+1) →
    CauchyRegularCurveData (d8GuardedGraphPoint gM ηM yM)
      (d8GuardedGraphVelocity gM ηM yM) (d8GuardedGraphAcceleration gM ηM yM)
      loM aM bM hiM 1 KM (BM+1) →
    let vP := d8GuardedGraphVelocity gP ηP yP
    let vM := d8GuardedGraphVelocity gM ηM yM
    let LP := cauchyCurveArclength vP aP bP
    let LM := cauchyCurveArclength vM aM bM
    let γP := cauchyCurveArclengthParam (d8GuardedGraphPoint gP ηP yP) vP aP loP hiP
    let γM := cauchyCurveArclengthParam (d8GuardedGraphPoint gM ηM yM) vM aM loM hiM
    let wP := cauchyCurveArclengthTangent vP aP loP hiP
    let wM := cauchyCurveArclengthTangent vM aM loM hiM
    let δ := (2*min k ρ)/Real.sqrt (1+M^2)
    let cap := √(LP*LM)/(2*Real.pi*δ)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LM) γP γM wM σ T ∧
      CauchyEndpointBlockRep (Icc 0 LM) (Icc 0 LP) γM γP wP τ U := by
  intro gP gM hLip HP HM vP vM LP LM γP γM wP wM δ cap
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (mul_pos (by norm_num) (lt_min hk hρ)) (Real.sqrt_pos.2 (by positivity))
  have hP : CauchyFiniteArcData γP wP LP := (d8GuardedGraph_finiteArclength hηP HP).1.toFiniteArcData
  have hL : CauchyFiniteArcData γM wM LM := (d8GuardedGraph_finiteArclength hηM HM).1.toFiniteArcData
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LM) :
      δ ≤ ‖γP s-γM t‖ := by
    let i := cauchyCurveArclengthInv vP aP loP hiP s
    let j := cauchyCurveArclengthInv vM aM loM hiM t
    have hi : i ∈ Icc aP bP := HP.inverse_mem hs
    have hj : j ∈ Icc aM bM := HM.inverse_mem ht
    have hy : yP+ηP*i ∈ Y := hYP hi
    have hz : yM+ηM*j ∈ Y := hYM hj
    have H := joinedPhysical_euclidean_gap (l := l) (r := r) (a := a) (w := w) (ρ := ρ)
      (s := k) (A := M) (Y := Y) (χ := χ) (xPlus := xP) (xMinus := xM)
      hw hρ.le hk.le hM hPlus hMinus hLip hy hz
    rw [dist_eq_norm] at H
    exact H
  exact cauchyEndpointSeparatedArcs_both hP hL hσ hτ hδ hsep

end
end Nuttall.DeficitI
