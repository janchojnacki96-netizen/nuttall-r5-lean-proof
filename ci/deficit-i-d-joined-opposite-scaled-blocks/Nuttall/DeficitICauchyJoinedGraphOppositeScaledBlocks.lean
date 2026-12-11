import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyScaledSubdivisionBlocks

/-!
# Uniform true arclength cells of opposite joined banks

C supplies the signed collar margin in one common guard. Transport its
physical distance inequality by the exact arclength images, then use
the scaled subdivision block. No uniform bound is inferred by merely
compressing the already bounded whole-parent operators.
-/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

noncomputable section

theorem d8JoinedPhysical_opposite_scaled_crossOperators
    {Y : Set ℝ} {χ xP xM : ℝ → ℝ}
    {l r a w ρ β M ηP yP loP aP bP hiP BP KP ηM yM loM aM bM hiM BM KM : ℝ}
    {σ τ : ℂ}
    (hw : 0 < w) (hρ : 0 < ρ) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hPlus : ∀ y ∈ Y, y < r ∨ y ≤ l → β*ρ ≤ xP y-χ y)
    (hMinus : ∀ y ∈ Y, y < r ∨ y ≤ l → β*ρ ≤ χ y-xM y)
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
    let c := (2*β)/Real.sqrt (1+M^2)
    let κP := cauchyArcScaleCurvature (2*KP) ρ
    let κM := cauchyArcScaleCurvature (2*KM) ρ
    ∀ (i : Fin (cauchyArcSubdivision_count κP LP)) (j : Fin (cauchyArcSubdivision_count κM LM)),
    let u := cauchyArcSubdivision_start κP LP i
    let v := cauchyArcSubdivision_start κM LM j
    let ℓ := cauchyArcSubdivision_length κP LP
    let m := cauchyArcSubdivision_length κM LM
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*Real.pi*c) ∧ ‖U‖ ≤ 1/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 m)
        (fun s => γP (u+s)) (fun t => γM (v+t)) (fun t => wM (v+t)) σ T ∧
      CauchyEndpointBlockRep (Icc 0 m) (Icc 0 ℓ)
        (fun t => γM (v+t)) (fun s => γP (u+s)) (fun s => wP (u+s)) τ U := by
  intro gP gM hLip HP HM vP vM LP LM γP γM wP wM c
  have DP := d8GuardedGraph_finiteArclength hηP HP
  have DM := d8GuardedGraph_finiteArclength hηM HM
  have AP : CauchyBoundedCurvatureArcData γP wP (2*KP) LP := DP.1
  have AM : CauchyBoundedCurvatureArcData γM wM (2*KM) LM := DM.1
  have hIP : γP '' Icc 0 LP = (d8GuardedGraphPoint gP ηP yP) '' Icc aP bP := DP.2.1
  have hIM : γM '' Icc 0 LM = (d8GuardedGraphPoint gM ηM yM) '' Icc aM bM := DM.2.1
  have hc : 0 < c :=
    div_pos (mul_pos (by norm_num) hβ) (Real.sqrt_pos.2 (by positivity))
  have hβρ : β*ρ ≤ ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ₁ hρ.le
  have hscale : c*ρ = (2*(β*ρ))/Real.sqrt (1+M^2) := by
    dsimp only [c]
    ring
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LM) :
      c*ρ ≤ ‖γP s-γM t‖ := by
    have hs' : γP s ∈ γP '' Icc 0 LP := mem_image_of_mem γP hs
    have ht' : γM t ∈ γM '' Icc 0 LM := mem_image_of_mem γM ht
    rw [hIP] at hs'
    rw [hIM] at ht'
    obtain ⟨u, hu, hu'⟩ := hs'
    obtain ⟨v, hv, hv'⟩ := ht'
    have H := joinedPhysical_euclidean_gap (l := l) (r := r) (a := a) (w := w) (ρ := ρ)
      (s := β*ρ) (A := M) (Y := Y) (χ := χ) (xPlus := xP) (xMinus := xM)
      hw hρ.le (mul_nonneg hβ.le hρ.le) hM hPlus hMinus hLip (hYP hu) (hYM hv)
    rw [dist_eq_norm, min_eq_left hβρ] at H
    change (2*(β*ρ))/Real.sqrt (1+M^2) ≤
      ‖d8GuardedGraphPoint gP ηP yP u-d8GuardedGraphPoint gM ηM yM v‖ at H
    rw [hu', hv'] at H
    exact hscale.trans_le H
  exact cauchyEndpointScaledSubdivisionSeparated_both AP AM hσ hτ hρ hc hsep

end
end Nuttall.DeficitI
