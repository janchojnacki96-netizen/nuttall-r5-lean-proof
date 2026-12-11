import Nuttall.DeficitICauchyLensPhysicalTurn

/-!
The two normalized physical Schur blocks at the left Airy-turn seam,
on the entire certified collar and the entire certified turn. Only the
estimate reverses the collar coordinate, not either physical source.
-/

namespace Nuttall.DeficitI

open Set
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

theorem CauchyLensEndpointCollar.wholeTurn_touchingOperators
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ}
    {F : ℂ → ℂ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁ * ρ)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁*ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ A.side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ A.side
    let L := cauchyCurveArclength w d (2*d)
    let η := cauchyCurveArclengthParam ψ w d (d/2) S
    let u := cauchyCurveArclengthTangent w d (d/2) S
    let B := ((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B/2 ∧ ‖U‖ ≤ B/2 ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 L) A.point η u σ T ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 A.len) η A.point A.velocity τ U := by
  intro d ψ w L η u B
  let c := B⁻¹
  have hB : 0 < B := by unfold B d8LensTurnSpeedCap; positivity
  have hc' : 0 < c := inv_pos.mpr hB
  have H := D.regular_lensTurn A.side hρ hc hC hsmall hdlo hdhi hCap
  have hP : CauchyFiniteArcData η u L := H.arclengthParam.toFiniteArcData
  have hsep (s : ℝ) (hs : s ∈ Icc 0 A.len) (t : ℝ) (ht : t ∈ Icc 0 L) :
      c*(s+t) ≤ ‖A.point (cauchyEndpointFlip A.len true s) -
        η (cauchyEndpointFlip L false t)‖ := by
    have hx : A.len-s ∈ Icc 0 A.len := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have h := A.point_turn_arclength_touching_gap_of_physical_inverse D hZ hstop
      hρ hc hC hsmall hdlo hdhi hCap hx ht
    change (A.len-(A.len-s)+t)/B ≤ ‖η t - A.point (A.len-s)‖ at h
    rw [sub_sub_cancel, norm_sub_rev] at h
    change B⁻¹*(s+t) ≤ ‖A.point (A.len-s)-η t‖
    rwa [← div_eq_inv_mul]
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 A.len) :
      c*(s+t) ≤ ‖η (cauchyEndpointFlip L false s) -
        A.point (cauchyEndpointFlip A.len true t)‖ := by
    rw [norm_sub_rev, add_comm s t]
    exact hsep t ht s hs
  obtain ⟨T, hT, hTrep⟩ := cauchyEndpointTouchingArcs A.finiteData hP true false hσ hc' hsep
  obtain ⟨U, hU, hUrep⟩ := cauchyEndpointTouchingArcs hP A.finiteData false true hτ hc' hsep'
  have he : 1/(2*c) = B/2 := by
    change 1/(2 * B⁻¹) = B/2
    rw [← div_eq_mul_inv, div_div_eq_mul_div, one_mul]
  rw [he] at hT hU
  exact ⟨T, U, hT, hU, hTrep, hUrep⟩

end
end Nuttall.DeficitI
