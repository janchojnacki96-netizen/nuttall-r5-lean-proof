import Nuttall.DeficitIPhysicalHeightGraphStrictSideConnected
import Nuttall.DeficitIActualNativeTurnAngularLabelPersistence

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

/-- The true stopped turn profile carries the same angular label on
the *whole* ordinary side of its selected height graph as on the
checked canonical signed normal samples. The only geometric
incidence input is isolation of this exact rail inside the actual
chart neighborhood; no full side label is postulated. -/
theorem actual_native_turn_angular_label_eventually_on_strict_graph_side
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right west : Bool) {ρ : ℝ}
    (hρ : 0<ρ) (hSmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (Sum.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {w : ℂ} {lo hi : ℝ} (X : ℝ → ℝ) (hX : ContinuousOn X (Ioo lo hi))
    (hy : w.im ∈ Ioo lo hi) (hw : w.re = X w.im)
    (U : Set ℂ) (hU : U ∈ 𝓝 w)
    (hGuard : ∀ z∈U, z∈closedBall a₀ q.R ∧
      ‖F z‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ)) ∧ F z∈slitPlane ∧
      (if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0))
    (hRail : ∀ z∈U, z∈(M (Sum.inl (tipUpper,false))).closedSource →
      z.re = X z.im)
    (normal : ℝ → ℂ) (label : Option Bool) :
    let side := {z : ℂ | if west then z.re < X z.im else X z.im < z.re}
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    Tendsto normal (𝓝[>] (0:ℝ)) (𝓝[side] w) →
    (∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper θ (F (normal t)) = label) →
    ∀ᶠ z in 𝓝[side] w, endpointTwoLipAngularRegion tipUpper θ (F z) = label := by
  intro side θ hNormal hLabel
  obtain ⟨C,hConn,hSub,hC⟩ :=
    physical_height_graph_strict_side_has_preconnected_nhdsWithin X hX hy hw U hU west
  have hN : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), normal t ∈ C := hNormal.eventually hC
  have hBoth : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      normal t ∈ C ∧ endpointTwoLipAngularRegion tipUpper θ (F (normal t)) = label :=
    hN.and hLabel
  obtain ⟨t,ht,hLab⟩ := hBoth.exists
  have hG (z : ℂ) (hz : z∈C) := hGuard z (hSub hz).1
  have hMiss (z : ℂ) (hz : z∈C) : z∉(M (Sum.inl (tipUpper,false))).closedSource := by
    intro h
    have hh := hRail z (hSub hz).1 h
    have hs := (hSub hz).2
    change (if west then z.re < X z.im else X z.im < z.re) at hs
    rw [hh] at hs
    cases west <;> exact (lt_irrefl _) hs
  have hEvent : ∀ᶠ z in 𝓝[side] w, z∈C := hC
  filter_upwards [hEvent] with z hz
  exact (actual_turn_angular_label_constant_in_one_component D tipUpper right hρ hSmall hCap
    M hLiteral hConn (fun z hz => (hG z hz).1) (fun z hz => (hG z hz).2.1)
    (fun z hz => (hG z hz).2.2.1) (fun z hz => (hG z hz).2.2.2) hMiss hz ht).trans hLab

end
end Nuttall.DeficitI
