import Nuttall.DeficitIActualTurnUpperDetourSameChartLabel

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2000000 in
/-- A vertical path from a same-chart point above the actual local
turn graph to the certified upper detour preserves its physical
angular label. The graph premise is injectivity of the REAL
coordinate of the literal native parameter on the local clip:
a contact on the vertical line would come from precisely that
one native parameter, whose height is strictly below the sample.
The two outside segments can use separate graph parameters and
vertical paths. This is not a claim about the pocket interior. -/
theorem actual_turn_two_above_graph_samples_match_upper_detour
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ L R y₁ y₂ Y₁ Y₂ t₁ t₂ : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {B : Set ℂ} (hBox : B⊆closedBall a₀ q.R)
    (hRadii : ∀ z∈B, ‖F z‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hSlit : ∀ z∈B, F z∈Complex.slitPlane)
    (hHalf : ∀ z∈B, if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0) :
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) t)
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let label := fun z : ℂ => endpointTwoLipAngularRegion tipUpper θ (F z)
    let V := fun t y : ℝ => ((P t).re:ℂ)+(y:ℂ)*I
    (∀ z∈B, z∈(M (.inl (tipUpper,false))).closedSource → z∈P '' Ioo L R) →
    InjOn (fun t => (P t).re) (Ioo L R) →
    t₁∈Ioo L R → t₂∈Ioo L R →
    (P t₁).im<y₁ → (P t₂).im<y₂ → y₁≤Y₁ → y₂≤Y₂ →
    (∀ y∈Icc y₁ Y₁, V t₁ y∈B) → (∀ y∈Icc y₂ Y₂, V t₂ y∈B) →
    label (V t₁ Y₁)=label (V t₂ Y₂) →
    label (V t₁ y₁)=label (V t₂ y₂) := by
  intro P θ label V hLocal hRe ht₁ ht₂ hlow₁ hlow₂ hle₁ hle₂ hV₁ hV₂ hTop
  have hOne (t y Y : ℝ) (ht : t∈Ioo L R) (hY : (P t).im<y)
      (hyY : y≤Y) (hSeg : ∀ v∈Icc y Y, V t v∈B) : label (V t y)=label (V t Y) := by
    let Q := (V t) '' Icc y Y
    have hVcont : Continuous (V t) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hConn : IsPreconnected Q :=
      (convex_Icc y Y).isPreconnected.image (V t) hVcont.continuousOn
    have hQB : Q⊆B := by
      rintro _ ⟨v,hv,rfl⟩
      exact hSeg v hv
    have hMiss (z : ℂ) (hz : z∈Q) : z∉(M (.inl (tipUpper,false))).closedSource := by
      intro hm
      obtain ⟨r,hr,hrz⟩ := hLocal z (hQB hz) hm
      obtain ⟨v,hv,hvz⟩ := hz
      have e : P r=V t v := hrz.trans hvz.symm
      have hre : (P r).re=(P t).re := by
        simpa [V,Complex.add_re,Complex.mul_re] using congrArg Complex.re e
      have hrEq : r=t := hRe hr ht hre
      have him : (P t).im=v := by
        simpa [hrEq,V,Complex.add_im,Complex.mul_im] using congrArg Complex.im e
      exact (not_le_of_gt hY) (him.symm ▸ hv.1)
    exact actual_turn_angular_label_constant_in_one_component D tipUpper right hρ hsmall hCap
      M hLiteral hConn (hQB.trans hBox)
      (fun z hz => hRadii z (hQB hz)) (fun z hz => hSlit z (hQB hz))
      (fun z hz => hHalf z (hQB hz)) hMiss
      (mem_image_of_mem _ ⟨le_rfl,hyY⟩) (mem_image_of_mem _ ⟨hyY,le_rfl⟩)
  exact (hOne t₁ y₁ Y₁ ht₁ hlow₁ hle₁ hV₁).trans
    (hTop.trans (hOne t₂ y₂ Y₂ ht₂ hlow₂ hle₂ hV₂).symm)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_two_above_graph_samples_match_upper_detour
