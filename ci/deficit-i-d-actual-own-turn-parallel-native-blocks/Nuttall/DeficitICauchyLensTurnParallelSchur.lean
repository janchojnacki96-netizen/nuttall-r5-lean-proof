import Nuttall.DeficitICauchyLensTurnParallelJoin

/-!
The two physical Schur blocks at the right Airy-turn seam. The turn
parameter is reversed only for the separation estimate; the result
acts in the original padded arclength coordinates with the original
source tangents and independently specified orientation signs.
-/

namespace Nuttall.DeficitI

open Set
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- Both normalized Cauchy blocks for the adjacent physical turn and
parallel arc, with their actual integrals in canonical arclength. -/
theorem PhysicalEndpointInverseCertificate.turn_parallel_touchingOperators
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w d (2*d)
    let M := cauchyCurveArclength w (2*d) E
    let γ := cauchyCurveArclengthParam ψ w d (d/2) S
    let η := cauchyCurveArclengthParam ψ w (2*d) (d/2) S
    let v := cauchyCurveArclengthTangent w d (d/2) S
    let u := cauchyCurveArclengthTangent w (2*d) (d/2) S
    let B := ((10/9 : ℝ) * dhi) * d8LensTurnSpeedCap dlo
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B/2 ∧ ‖U‖ ≤ B/2 ∧
        CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η u σ T ∧
        CauchyEndpointBlockRep (Icc 0 M) (Icc 0 L) η γ v τ U := by
  intro d ψ w L M γ η v u B
  let c := B⁻¹
  have hB : 0 < B := by unfold B d8LensTurnSpeedCap; positivity
  have hc' : 0 < c := inv_pos.mpr hB
  have H := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi (hE.trans_lt hES)
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hA : CauchyFiniteArcData γ v L := H.arclengthParam.toFiniteArcData
  have hP : CauchyFiniteArcData η u M := P.arclengthParam.toFiniteArcData
  have hG := D.turn_parallel_arclength_touching_gap side hρ hc hC hsmall hdlo hdhi hE hES
  have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 M) :
      c*(s+t) ≤ ‖γ (cauchyEndpointFlip L true s) - η (cauchyEndpointFlip M false t)‖ := by
    have hs' : L-s ∈ Icc 0 L := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have h := hG (L-s) hs' t ht
    change (L-(L-s)+t)/B ≤ ‖η t - γ (L-s)‖ at h
    rw [sub_sub_cancel, norm_sub_rev] at h
    change B⁻¹ * (s+t) ≤ ‖γ (L-s) - η t‖
    rwa [← div_eq_inv_mul]
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 M) (t : ℝ) (ht : t ∈ Icc 0 L) :
      c*(s+t) ≤ ‖η (cauchyEndpointFlip M false s) - γ (cauchyEndpointFlip L true t)‖ := by
    rw [norm_sub_rev, add_comm s t]
    exact hsep t ht s hs
  obtain ⟨T, hT, hTrep⟩ := cauchyEndpointTouchingArcs hA hP true false hσ hc' hsep
  obtain ⟨U, hU, hUrep⟩ := cauchyEndpointTouchingArcs hP hA false true hτ hc' hsep'
  have he : 1/(2*c) = B/2 := by
    change 1/(2 * B⁻¹) = B/2
    rw [← div_eq_mul_inv, div_div_eq_mul_div, one_mul]
  rw [he] at hT hU
  exact ⟨T, U, hT, hU, hTrep, hUrep⟩

end
end Nuttall.DeficitI

