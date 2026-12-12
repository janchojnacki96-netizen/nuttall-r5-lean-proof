import Nuttall.DeficitICauchyNativeCellSeparatedBlock

/-! The existing endpoint-touching Schur operators in both orders
on the real native supports. The flips only count distance from
the physical shared node, and the normalized operator still uses
the literal original signed source tangent and measure. -/

noncomputable section

open Complex Set MeasureTheory

namespace Nuttall.DeficitI.CauchyNativeParentArcCell

private theorem endpointFlip_mem {L s : ℝ} (r : Bool) (hs : s ∈ Icc 0 L) :
    cauchyEndpointFlip L r s ∈ Icc 0 L := by
  cases r
  · simpa [cauchyEndpointFlip] using hs
  · have H : L-s ∈ Icc 0 L := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    simpa [cauchyEndpointFlip] using H

theorem touchingBlocks_actual
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ}
    {L M a b κ κ' ℓ m c : ℝ} {σ τ : ℂ}
    (D : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (E : CauchyNativeParentArcCell B μ w M b κ' m)
    (r q : Bool) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) (hc : 0 < c)
    (hsep : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 m, c*(s+t) ≤
      ‖A.point (cauchyEndpointFlip ℓ r s)-B.point (cauchyEndpointFlip m q t)‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 m) :
      c*(s+t) ≤ ‖γ (a+cauchyEndpointFlip ℓ r s)-μ (b+cauchyEndpointFlip m q t)‖ := by
    have hsA : cauchyEndpointFlip ℓ r s ∈ A.support := D.support.symm ▸ endpointFlip_mem r hs
    have htB : cauchyEndpointFlip m q t ∈ B.support := E.support.symm ▸ endpointFlip_mem q ht
    have H := hsep s hs t ht
    rwa [D.point hsA,E.point htB] at H
  obtain ⟨T,hT,hTR⟩ := cauchyEndpointTouchingArcs D.shortData.toFiniteArcData
    E.shortData.toFiniteArcData r q hσ hc hsep'
  obtain ⟨U,hU,hUR⟩ := cauchyEndpointTouchingArcs E.shortData.toFiniteArcData
    D.shortData.toFiniteArcData q r hτ hc (by
      intro t ht s hs
      rw [add_comm t s,norm_sub_rev]
      exact hsep' s hs t ht)
  rw [← D.support,← E.support] at hTR hUR
  exact ⟨T,U,hT,hU,hTR.congrOn B.support_measurable
      (fun _ hs => (D.point hs).symm) (fun _ ht => (E.point ht).symm) (fun _ ht => (E.tangent ht).symm),
    hUR.congrOn A.support_measurable
      (fun _ ht => (E.point ht).symm) (fun _ hs => (D.point hs).symm) (fun _ hs => (D.tangent hs).symm)⟩

end Nuttall.DeficitI.CauchyNativeParentArcCell
