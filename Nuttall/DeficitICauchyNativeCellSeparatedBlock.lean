import Nuttall.DeficitICauchyActualNativeShortRadialSources
import Nuttall.DeficitICauchyLensEndpointBlock

/-! Transport the existing separated finite operator to the exact
point/tangent representatives of native arclength cell sources.
No change of domain, sign, measure or geometry is hidden in the
transport. -/

noncomputable section

open Complex Set MeasureTheory Filter

namespace Nuttall.DeficitI

theorem CauchyEndpointBlockRep.congrOn
    {S R : Set ℝ} (hR : MeasurableSet R)
    {γ η v γ' η' v' : ℝ → ℂ} {σ : ℂ} {T : CauchyArcOp}
    (hγ : EqOn γ γ' S) (hη : EqOn η η' R) (hv : EqOn v v' R)
    (H : CauchyEndpointBlockRep S R γ η v σ T) :
    CauchyEndpointBlockRep S R γ' η' v' σ T := by
  intro f
  filter_upwards [H f] with s hs
  rw [hs]
  unfold cauchySeparatedPhysicalApply
  by_cases hS : s ∈ S
  · rw [indicator_of_mem hS,indicator_of_mem hS]
    apply setIntegral_congr_fun hR
    intro t ht
    change (cauchyArcCauchyScale σ * (v t/(η t-γ s)))*f t =
      (cauchyArcCauchyScale σ * (v' t/(η' t-γ' s)))*f t
    rw [hγ hS,hη ht,hv ht]
  · rw [indicator_of_notMem hS,indicator_of_notMem hS]

namespace CauchyNativeParentArcCell

theorem separatedBlocks_actual
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ}
    {L M a b κ κ' ℓ m δ : ℝ} {σ τ : ℂ}
    (D : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (E : CauchyNativeParentArcCell B μ w M b κ' m)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) (hδ : 0 < δ)
    (hsep : ∀ s ∈ A.support, ∀ t ∈ B.support, δ ≤ ‖A.point s-B.point t‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ √(ℓ*m)/(2*Real.pi*δ) ∧ ‖U‖ ≤ √(ℓ*m)/(2*Real.pi*δ) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 m) :
      δ ≤ ‖γ (a+s)-μ (b+t)‖ := by
    have hsA : s ∈ A.support := D.support.symm ▸ hs
    have htB : t ∈ B.support := E.support.symm ▸ ht
    have H := hsep s hsA t htB
    rwa [D.point hsA,E.point htB] at H
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchyEndpointSeparatedArcs_both
    D.shortData.toFiniteArcData E.shortData.toFiniteArcData hσ hτ hδ hsep'
  rw [← D.support,← E.support] at hTR hUR
  exact ⟨T,U,hT,hU,hTR.congrOn B.support_measurable
      (fun _ hs => (D.point hs).symm) (fun _ ht => (E.point ht).symm) (fun _ ht => (E.tangent ht).symm),
    hUR.congrOn A.support_measurable
      (fun _ ht => (E.point ht).symm) (fun _ hs => (D.point hs).symm) (fun _ hs => (D.tangent hs).symm)⟩

end CauchyNativeParentArcCell
end Nuttall.DeficitI
