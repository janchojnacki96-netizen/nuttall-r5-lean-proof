import Nuttall.DeficitIActualTurnUpperDetourNativeNormalLabel
import Nuttall.DeficitIActualTurnSelectedOutwardSamplesGuardedJoin

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Two selected outward samples at the actual strict turn have the
literal opened-contour label of its upward native normal. The
second guard disk is chosen INSIDE the first certified C-normal
label disk, so its top reference is in the overlap. -/
theorem PhysicalEndpointInverseCertificate.actual_turn_selected_outward_samples_have_native_upper_label
    {q : LensCommonCollar.Scales} {A : ℂ} {L F₁ F₂ : ℂ→ℂ}
    {ρ dlo dhi ℓ t₀ r : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (tipUpper right : Bool)
    (CD : LensCommonCollar.Chart q A (fun z => L (z-A)) F₁ F₂ D.Z D.Z₁ (if tipUpper then 1 else -1))
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hRange : Icc ℓ r ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ))) (hlt : ℓ<t₀) (htr : t₀<r)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      D.Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ : ℝ} (hδ : 0<δ) :
    let T := D.nativeTurnFrame ρ q.c₁ q.C₁ tipUpper right
    let s := cauchyCurveArclength T.rawVelocity T.start t₀
    let P := T.rawPoint
    let X := fun t : ℝ => (P t).re
    let H := fun t : ℝ => (P t).im
    let z₀ := P t₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let label := fun z : ℂ => endpointTwoLipAngularRegion tipUpper θ (L (z-A))
    let V := fun t y : ℝ => ((X t:ℝ):ℂ)+(y:ℂ)*I
    let η : ℝ := if tipUpper then -1 else 1
    deriv H t₀=0 → z₀∈ball A q.R →
    (∀ z∈closedBall z₀ δ, z∈(M (.inl (tipUpper,false))).closedSource → z∈P '' Ioo ℓ r) →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    StrictMonoOn H (Icc ℓ t₀) → StrictAntiOn H (Icc t₀ r) →
    (StrictMonoOn X (Icc ℓ r) ∨ StrictAntiOn X (Icc ℓ r)) →
    ∃ τ : ℝ, (τ=1 ∨ τ= -1) ∧ 0<(η*τ)*(T.tangent s).re ∧ T.point s=z₀ ∧
      ∃ ε∈Ioc 0 δ,
      let Y := z₀.im+ε/4
      let CLabel := if τ=1 then (if right then some false else none) else (if right then none else some true)
      ∀ᶠ y in 𝓝[<] (H t₀),
        ∃ l∈Ioo ℓ t₀, ∃ k∈Ioo t₀ r, H l=y ∧ H k=y ∧
        ∃ u∈Ioo ℓ l, ∃ v∈Ioo k r, H u<y ∧ H v<y ∧
        ((X u<X l ∧ X l<X k ∧ X k<X v) ∨
          (X v<X k ∧ X k<X l ∧ X l<X u)) ∧
        (∀ h∈Icc y Y, V u h∈ball z₀ ε ∧ V v h∈ball z₀ ε) ∧
        label (V u y)=CLabel ∧ label (V v y)=CLabel := by
  intro T s P X H z₀ θ label V η hStat hWin hLocal hAbove hInc hDec hReal
  obtain ⟨τ,hτ,hDir,hPoint,_,d,hd,hAnchor⟩ :=
    D.actual_turn_upper_detour_label_from_native_normal tipUpper right CD
      hρ hsmall hCap hdlo hdhi hF ht₀ M hLiteral hδ hStat hWin hAbove
  let δ' := min δ d
  have hδ' : 0<δ' := lt_min hδ hd.1
  have hSub : closedBall z₀ δ'⊆closedBall z₀ δ :=
    fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans (min_le_left _ _))
  obtain ⟨ε,hε,hSamples⟩ :=
    actual_turn_selected_outward_samples_share_upper_label CD tipUpper right hρ hsmall hCap
      hRange hlt htr M hLiteral hδ' hWin (fun z hz => hLocal z (hSub hz))
      (fun z hz => hAbove z (hSub hz)) hInc hDec hReal
  let Y := z₀.im+ε/4
  let refPt := ((z₀.re:ℝ):ℂ)+(Y:ℂ)*I
  have hRefEq : refPt-z₀=((ε/4:ℝ):ℂ)*I := by
    dsimp only [refPt,Y]
    push_cast
    linear_combination Complex.re_add_im z₀
  have hQuarter : (0:ℝ)<ε/4 := div_pos hε.1 (by norm_num)
  have hRefBall : refPt∈ball z₀ d := by
    rw [Metric.mem_ball,dist_eq_norm,hRefEq,Complex.norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQuarter]
    have he : ε≤d := hε.2.trans (min_le_right _ _)
    linarith only [he,hd.1]
  have hRefUp : z₀.im<refPt.im := by
    have H0 : refPt.im=Y := by simp [refPt,Complex.add_im,Complex.mul_im]
    rw [H0]
    exact lt_add_of_pos_right _ hQuarter
  have hL := hAnchor refPt hRefBall hRefUp
  refine ⟨τ,hτ,hDir,hPoint,ε,⟨hε.1,hε.2.trans (min_le_left _ _)⟩,?_⟩
  filter_upwards [hSamples] with y hy
  obtain ⟨l,hl,k,hk,hly,hky,u,hu,v,hv,huH,hvH,hOrd,hSeg,huLab,hvLab⟩ := hy
  exact ⟨l,hl,k,hk,hly,hky,u,hu,v,hv,huH,hvH,hOrd,hSeg,huLab.trans hL,hvLab.trans hL⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_turn_selected_outward_samples_have_native_upper_label
