import Nuttall.DeficitIIFirstModeD9NativeCircleHUniformBound
import Nuttall.DeficitIIFirstModeD9NativeBankMajorant

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- Both banks on the same physical cell are square-integrable once
the sampled row is continuous on an eventual measurable good set.
The limits can be furnished by the actual signed circle trace. -/
theorem firstMode_native_circle_H_banks_memLp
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
    (bank : Bool → ℝ → D8Row) (good : Set ℂ)
    (hGood : MeasurableSet good)
    (hCont : ContinuousOn (firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell) good) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    let μ := (volume : Measure ℝ).restrict A.support
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    let P := fun (side : Bool) v s =>
      d10StoppedProbe circle kind (if side then 1 else -1) v i s
    IsCompact A.support →
    (∀ side, ∀ᵐ s ∂μ, ∀ᶠ n in atTop, P side (κ n) s∈good) →
    (∀ side, ∀ᵐ s ∂μ, Tendsto (fun v => (H (P side v s)).ofLp)
      (𝓝[>] (0:ℝ)) (𝓝 ((bank side s).ofLp))) →
    ∀ side, MemLp (bank side) 2 μ := by
  intro i A μ H P hCompact hMiss hBanks side
  let τ : ℝ := if side then 1 else -1
  obtain ⟨bound,hNonneg,hBound⟩ := firstMode_native_circle_H_probes_uniform G DC HS
    hq hu hd hρ hr hM hρR hρS hTips hRad hEven c ell D hFrames hδ hC hClip
    hDX hDC hD₂ hI tip cell child hCut circle kind τ κ hκ
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hCompact.measure_lt_top.ne
  apply firstMode_native_bank_memLp_of_good_probes_and_majorant G circle kind i
    τ κ H (bank side) good hGood hCont (fun _ => bound)
  · exact hMiss side
  · intro j
    filter_upwards [hBanks side] with s hs
    exact (continuous_apply j).continuousAt.tendsto.comp (hs.comp hκ)
  · exact memLp_const bound
  · filter_upwards [hBound] with s hs
    exact hs.mono (fun _ hn => by simpa only [Real.norm_eq_abs,abs_of_nonneg hNonneg] using hn)

end
end Nuttall.DeficitII
