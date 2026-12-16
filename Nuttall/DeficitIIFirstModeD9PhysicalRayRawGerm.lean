import Nuttall.DeficitIIFirstModePhysicalExteriorRayAmbient

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot LensCommonCollar
open SzegoLocalTubeBound LowerEndpointGraph HomogeneousRow PhysicalPhaseAdapter TruncatedDeformation OuterLog
open scoped Topology
noncomputable section

set_option autoImplicit false

/-- The selected physical stopped row agrees, throughout a neighborhood
of any positive exterior-ray parameter, with the exact raw-none row.
No integration, bank limit or equality of phase and row degrees is needed. -/
theorem firstMode_stopped_H_eventually_raw_none_on_physical_outRay
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {q p : ℕ} (coef : Fin p → ℂ)
    {a b u h R lam d ε ρ s : ℝ} {χ : ℝ → ℝ} (tip : Bool)
    (C : Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hTip : ∀ j, (stop.E j).chart.tip = cartPoint a (LensHorizontalOverlap.sideSign j*b))
    (hRho : ∀ j, (stop.E j).ρ = ρ)
    (hO : (stop.E tip).o = if tip then I else -I)
    (hr : ρ ∈ Ioc 0 stop.Q.ρmax) (hs : 0 < s)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hb : 0 < b) (ell : ℂ) :
    let v := (stop.E tip).outRay s
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell
    H =ᶠ[𝓝 v] firstModeLipRawRow q p a b u h R lam d ε χ coef ell none := by
  intro v H
  have hB (i : Bool) : (stop.E i).chart.tip.im = LensHorizontalOverlap.sideSign i*b := by
    rw [hTip i,cartPoint_im]
  obtain ⟨hV,hAt,hDisk⟩ :=
    d8ActualStoppedOutRay_physical_admission stop.E stop.Q stop.F F₁ F₂ Z₁ tip
      C hRho hB hO hr.1 hb hs
  have hTag := d8ActualStoppedOuterLensLabel_eventually_none_outRay stop.E stop.Q stop.F
    F₁ F₂ Z₁ tip (s := s) C hr hSmall hPad hWidth hOrder (add_pos hr.1 hs) χ hV hAt
  have hD (i : Bool) : ∀ᶠ z in 𝓝 v, (stop.E i).ρ < ‖z-(stop.E i).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk i))
  filter_upwards [hTag,hD false,hD true] with z hz h0 h1
  have hDz (i : Bool) : (stop.E i).ρ ≤ ‖z-(stop.E i).chart.tip‖ := by
    cases i
    · exact h0.le
    · exact h1.le
  change firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell z = _
  rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ coef ell hDz,hz]

end
end Nuttall.DeficitII
