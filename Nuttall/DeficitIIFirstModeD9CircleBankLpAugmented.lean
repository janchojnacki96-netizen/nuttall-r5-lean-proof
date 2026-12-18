import Nuttall.DeficitIIFirstModeD9NativeCircleBankLp
import Nuttall.DeficitIIFirstModeD9CircleProbeNonreal
import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrier

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- The good set for the two circle banks is the nonreal complement
of the very same augmented carrier. Analyticity and probe clearance
are receipts on this carrier, not on independent exceptional sets. -/
theorem firstMode_native_circle_H_banks_memLp_off_augmented
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ M Xr L η B K : ℝ} {χ χ₂ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (DC : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ (G.E true).chart.Z Z₁ 1)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hρ : 0<ρ) (hr : ρ<b) (hM : 1<M)
    (hρR : ρ ≤ G.Q.R) (hρS : G.Q.U*ρ ≤ G.Q.S)
    (hTips : ∀ t, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRad : ∀ t, (G.E t).ρ=ρ)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (c : Fin p → ℂ) (ell : ℂ)
    {Lc : Bool → ℂ → ℂ} {r S dl dh KD : Bool → ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (Lc t) (r t) (S t) (dl t) (dh t) (KD t))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hδ : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁)
    (hClip : ∀ t, G.Q.C₁*(G.E t).ρ≤S t)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}={z})
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (bank : Bool → ℝ → D8Row) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    let μ := (volume : Measure ℝ).restrict A.support
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let P := fun (side : Bool) v s =>
      d10StoppedProbe circle kind (if side then 1 else -1) v i s
    let F := ⋃ k, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ k
    MeasurableSet F →
    (∀ z∉F, z.im≠0 → ∀ j : Fin 2, AnalyticAt ℂ (fun w => (H w).ofLp j) z) →
    (∀ side, ∀ᵐ s ∂μ, ∀ᶠ v in 𝓝[>] (0:ℝ), P side v s∉F) →
    (∀ side, ∀ᵐ s ∂μ, Tendsto (fun v => (H (P side v s)).ofLp)
      (𝓝[>] (0:ℝ)) (𝓝 ((bank side s).ofLp))) →
    ∀ side, MemLp (bank side) 2 μ := by
  intro i A μ H P F hF hAnalytic hClear hBanks
  let good := Fᶜ ∩ {z : ℂ | z.im≠0}
  have hGood : MeasurableSet good :=
    hF.compl.inter ((isClosed_eq Complex.continuous_im continuous_const).isOpen_compl.measurableSet)
  have hCont : ContinuousOn H good := by
    intro z hz
    have hc : Tendsto (fun w => (H w).ofLp) (𝓝 z) (𝓝 ((H z).ofLp)) :=
      tendsto_pi_nhds.mpr (fun j => (hAnalytic z hz.1 hz.2 j).continuousAt.tendsto)
    have hh : ContinuousAt H z :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hc
    exact hh.continuousWithinAt
  have hc := firstMode_native_circle_support_isCompact G tip cell child
  have hne (side : Bool) := firstMode_native_circle_probes_eventually_nonreal G
    tip cell child (hTips tip) ((hRad tip).trans_lt hr) circle kind (if side then 1 else -1)
  have hMiss : ∀ side, ∀ᵐ s ∂μ, ∀ᶠ n in atTop, P side (κ n) s∈good := by
    intro side
    filter_upwards [hClear side,hne side] with s hclear hn
    exact hκ.eventually (hclear.and hn)
  exact firstMode_native_circle_H_banks_memLp G DC HS
    hq hu hd hρ hr hM hρR hρS hTips hRad hEven c ell D hFrames hδ hC hClip
    hDX hDC hD₂ hI tip cell child hCut circle kind κ hκ bank good hGood hCont hc hMiss hBanks

end
end Nuttall.DeficitII
