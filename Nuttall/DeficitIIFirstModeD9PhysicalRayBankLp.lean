import Nuttall.DeficitIIFirstModeD9PhysicalRayLocalBound
import Nuttall.DeficitIIFirstModeD9ContinuousOuterRayBanks
import Nuttall.DeficitIIFirstModeD9NativeRayBankLp
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- On the exact native ray, the actual stopped samples have a single
continuous Hilbert-row bank, in L² as soon as the stopped row has the
stated off-source decay. No global branch continuity is assumed. -/
theorem firstMode_stopped_ray_measurable_bank_memLp_of_decay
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
    ∃ B : ℝ → D8Row, ContinuousOn B (Ioi 0) ∧ MemLp B 2 μ ∧
      ∀ s>0, Tendsto (fun n => H (P n s)) atTop (𝓝 (B s)) := by
  intro i A H μ P
  have hb := HS.graph.height_pos
  have ht : (stop.E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    congr 1
    cases tip <;> simp [LensHorizontalOverlap.sideSign]
  obtain ⟨Bp,Bm,hBp,hBm,hBanks⟩ :=
    firstMode_vertical_outer_banks_continuous_on_native_ray (ell:=ell) coef tip HS hu hd hr.1 hI
  let B := fun s => if 0<τ then Bp s else Bm s
  have hBC : ContinuousOn B (Ioi (0:ℝ)) := by
    by_cases h : 0<τ
    · simpa only [B,if_pos h] using hBp
    · simpa only [B,if_neg h] using hBm
  have hSrc : A = (stop.E tip).analyticSource (.inr none) := rfl
  have hSupport : A.support = Ioi (0:ℝ) := by
    rw [hSrc]
    exact (stop.E tip).analyticSource_support (.inr none)
  have hS : ∀ᵐ s ∂μ, s∈Ioi (0:ℝ) := by
    rw [show μ = volume.restrict A.support from rfl, hSupport]
    exact ae_restrict_mem measurableSet_Ioi
  have hBL : AEStronglyMeasurable B μ := by
    let B₀ := (Ioi (0:ℝ)).piecewise B (fun _ => 0)
    have hMeas : Measurable B₀ :=
      hBC.measurable_piecewise continuousOn_const measurableSet_Ioi
    apply hMeas.aestronglyMeasurable.congr
    filter_upwards [hS] with s hs
    simp [B₀,Set.piecewise,hs]
  have hLimAll : ∀ s>0, Tendsto (fun n => H (P n s)) atTop (𝓝 (B s)) := by
    intro s hs
    let k := cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))
    let Raw := firstModeLipRawRow q p a b u h R lam d ε χ coef ell none
    let Bank := B s
    have hP := firstMode_native_ray_probe_tendsto_actual_side
      stop circle kind tip hs hτ ht (hRho tip) hO κ hκ
    have hLim : Tendsto (fun n => Raw (P n s)) atTop (𝓝 Bank) := by
      by_cases h : 0<τ
      · have hPL : Tendsto (fun n => P n s) atTop (𝓝[{w : ℂ | w.re<a}] k) := by
          simpa only [if_pos h] using hP
        simpa only [Bank,B,if_pos h,Function.comp_def] using (hBanks s hs).1.comp hPL
      · have hPR : Tendsto (fun n => P n s) atTop (𝓝[{w : ℂ | a<w.re}] k) := by
          simpa only [if_neg h] using hP
        simpa only [Bank,B,if_neg h,Function.comp_def] using (hBanks s hs).2.1.comp hPR
    have hRay : (stop.E tip).outRay s = k := by
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
      rw [ht,hRho tip,hO]
      cases tip <;> simp [k,cartPoint] <;> push_cast <;> ring
    have hEvent : H =ᶠ[𝓝 k] Raw := by
      rw [←hRay]
      exact firstMode_stopped_H_eventually_raw_none_on_physical_outRay
        stop F₁ F₂ Z₁ coef tip C hTip hRho hO hr hs hSmall hPad hWidth hOrder hb ell
    have hP' : Tendsto (fun n => P n s) atTop (𝓝 k) := hP.mono_right nhdsWithin_le_nhds
    have hEq : (fun n => H (P n s)) =ᶠ[atTop] (fun n => Raw (P n s)) :=
      hP'.eventually hEvent
    have hLimH : Tendsto (fun n => H (P n s)) atTop (𝓝 Bank) :=
      hLim.congr' hEq.symm
    exact hLimH
  let good := (range (physicalMomentPoint a b χ))ᶜ
  have hMiss : ∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good := by
    filter_upwards [hS] with s hs
    have hc : ∀ᶠ n in atTop, 0<κ n := hκ.eventually self_mem_nhdsWithin
    filter_upwards [hc] with n hn
    exact (firstMode_native_ray_probe_off_original_source_and_real stop circle kind tip
      hs hb hr.1 hn hτ ⟨HS.graph.left_end,HS.graph.right_end⟩ ht (hRho tip) hO).1
  have hCoord : ∀ k : Fin 2, ∀ᵐ s ∂μ,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k)) := by
    intro k
    filter_upwards [hS] with s hs
    have hEv : Continuous (fun v : D8Row => v.ofLp k) :=
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
    exact hEv.continuousAt.tendsto.comp (hLimAll s hs)
  have hNear : ∀ T : ℝ, 0<T → ∃ M : ℝ, 0≤M ∧
      ∀ᵐ s ∂μ, ‖A.point s‖<T → ∀ᶠ n in atTop, ‖H (P n s)‖≤M := by
    intro T _
    obtain ⟨M,hM,hN⟩ :=
      firstMode_stopped_ray_probe_locally_bounded (T:=T) stop F₁ F₂ Z₁ coef tip
        C hTip hRho hO hr hSmall hPad hWidth hOrder HS hu hd hI ell circle kind hτ κ hκ
    refine ⟨M,hM,?_⟩
    filter_upwards [hS] with s hs
    exact hN s hs
  have hre : (stop.E tip).chart.tip.re = a := by rw [ht,cartPoint_re]
  exact ⟨B,hBC,firstMode_native_ray_measurable_bank_memLp_of_local_bound_and_far_decay
    stop tip hC₀ hre hO circle kind τ κ hκ H B good hFar hBL hMiss hCoord hNear,hLimAll⟩

end
end Nuttall.DeficitII
