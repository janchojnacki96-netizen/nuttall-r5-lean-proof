import Nuttall.DeficitIIFirstModeD9PhysicalRayBankLp

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Transport continuity and the physical L² estimate to the prescribed bank,
using uniqueness on the actual ray probes rather than choosing a new row for
the square-trim jump. The off-source decay is an explicit input. -/
theorem firstMode_stopped_selected_ray_bank_continuous_memLp_of_decay
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {q p : ℕ} (coef : Fin p → ℂ)
    {a b u h R lam d ε ρ Xr L η B K : ℝ} {χ : ℝ → ℝ} {U V W : Set ℂ} (tip : Bool)
    (C : Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hTip : ∀ j, (stop.E j).chart.tip = cartPoint a (LensHorizontalOverlap.sideSign j*b))
    (hRho : ∀ j, (stop.E j).ρ = ρ)
    (hO : (stop.E tip).o = if tip then I else -I)
    (hr : ρ ∈ Ioc 0 stop.Q.ρmax)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0<u) (hd : 0<d)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ coef))
    (ell : ℂ) (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    {τ : ℝ} (hτ : τ≠0)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    {C₀ : ℝ} (hC₀ : 0≤C₀)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ,
      z∉range (physicalMomentPoint a b χ) →
        ‖firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell z‖≤C₀/‖z‖) :
    let i := c61RayIndex stop tip
    let A := d10StoppedSource stop.E stop.N stop.R i
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell
    let μ := (volume : Measure ℝ).restrict A.support
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    ∀ B : ℝ → D8Row,
    (∀ s > 0, Tendsto (fun n => H (P n s)) atTop (𝓝 (B s))) →
    ContinuousOn B (Ioi 0) ∧ MemLp B 2 μ := by
  intro i A H μ P B hB
  obtain ⟨B₀,hCont,hLp,hLim⟩ :=
    firstMode_stopped_ray_measurable_bank_memLp_of_decay
      stop F₁ F₂ Z₁ coef tip C hTip hRho hO hr hSmall hPad hWidth hOrder HS hu hd hI
      ell circle kind hτ κ hκ hC₀ hFar
  have hEq : Set.EqOn B B₀ (Ioi (0:ℝ)) := by
    intro s hs
    exact tendsto_nhds_unique (hB s hs) (hLim s hs)
  have hSupport : A.support = Ioi (0:ℝ) := by
    change ((stop.E tip).analyticSource (.inr none)).support = Ioi (0:ℝ)
    exact (stop.E tip).analyticSource_support (.inr none)
  have hS : ∀ᵐ s ∂μ, s ∈ Ioi (0:ℝ) := by
    rw [show μ = volume.restrict A.support from rfl, hSupport]
    exact ae_restrict_mem measurableSet_Ioi
  refine ⟨?_,?_⟩
  · apply hCont.congr
    intro s hs
    first | exact hEq hs | exact (hEq hs).symm
  · have hAE : B =ᵐ[μ] B₀ := by
      filter_upwards [hS] with s hs
      exact hEq hs
    exact (memLp_congr_ae hAE).2 hLp

end
end Nuttall.DeficitII
