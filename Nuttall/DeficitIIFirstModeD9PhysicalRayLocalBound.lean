import Nuttall.DeficitIIFirstModeD9CompactOuterRayBanks
import Nuttall.DeficitIIFirstModeD9PhysicalRayRawGerm
import Nuttall.DeficitIIFirstModeD9RayCompactCutoff
import Nuttall.DeficitIIFirstModeD9NativeRayProbeSideLimit

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- On the real initial piece of the native ray the actual stopped
row samples are eventually bounded by a single constant. No uniform
sample index and no estimate on the distant tail are assumed. -/
theorem firstMode_stopped_ray_probe_locally_bounded
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {q p : ℕ} (coef : Fin p → ℂ)
    {a b u h R lam d ε ρ T Xr L η B K : ℝ} {χ : ℝ → ℝ} {U V W : Set ℂ} (tip : Bool)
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
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let i := c61RayIndex stop tip
    let A := d10StoppedSource stop.E stop.N stop.R i
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell
    ∃ M ≥ 0, ∀ s>0, ‖A.point s‖<T →
      ∀ᶠ n in atTop, ‖H (d10StoppedProbe circle kind τ (κ n) i s)‖≤M := by
  intro i A H
  have hb := HS.graph.height_pos
  have ht : (stop.E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    congr 1
    cases tip <;> simp [LensHorizontalOverlap.sideSign]
  obtain ⟨Bp,Bm,M,hM,hBanks⟩ :=
    firstMode_vertical_outer_banks_compact_of_actual_data
      (ell:=ell) (T:=T) coef tip HS hu hd hr.1 hI
  refine ⟨M+1,by linarith,?_⟩
  intro s hs hNear
  have hPanel : s∈Icc 0 T :=
    firstMode_native_ray_mem_compact_panel_of_norm_lt stop tip hb hr.1 hs ht (hRho tip) hO hNear
  let k := cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))
  let P := fun n => d10StoppedProbe circle kind τ (κ n) i s
  let Raw := firstModeLipRawRow q p a b u h R lam d ε χ coef ell none
  let Bank := if 0<τ then Bp s else Bm s
  have hP := firstMode_native_ray_probe_tendsto_actual_side
    stop circle kind tip hs hτ ht (hRho tip) hO κ hκ
  have hLim : Tendsto (fun n => Raw (P n)) atTop (𝓝 Bank) := by
    by_cases h : 0<τ
    · have hPL : Tendsto P atTop (𝓝[{w : ℂ | w.re<a}] k) := by
        simpa only [if_pos h] using hP
      simpa only [Bank,if_pos h,Function.comp_def] using (hBanks s hPanel).1.comp hPL
    · have hPR : Tendsto P atTop (𝓝[{w : ℂ | a<w.re}] k) := by
        simpa only [if_neg h] using hP
      simpa only [Bank,if_neg h,Function.comp_def] using (hBanks s hPanel).2.1.comp hPR
  have hRay : (stop.E tip).outRay s = k := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [ht,hRho tip,hO]
    cases tip <;> simp [k,cartPoint] <;> push_cast <;> ring
  have hEvent : H =ᶠ[𝓝 k] Raw := by
    rw [←hRay]
    exact firstMode_stopped_H_eventually_raw_none_on_physical_outRay
      stop F₁ F₂ Z₁ coef tip C hTip hRho hO hr hs hSmall hPad hWidth hOrder hb ell
  have hP' : Tendsto P atTop (𝓝 k) := hP.mono_right nhdsWithin_le_nhds
  have hEq : (fun n => H (P n)) =ᶠ[atTop] (fun n => Raw (P n)) :=
    hP'.eventually hEvent
  have hLimH : Tendsto (fun n => H (P n)) atTop (𝓝 Bank) :=
    hLim.congr' hEq.symm
  have hBN : ‖Bank‖≤M := by
    by_cases h : 0<τ
    · simpa only [Bank,if_pos h] using (hBanks s hPanel).2.2.1
    · simpa only [Bank,if_neg h] using (hBanks s hPanel).2.2.2
  have hOpen : Iio (M+1)∈𝓝 ‖Bank‖ := Iio_mem_nhds (by linarith)
  exact ((continuous_norm.continuousAt.tendsto.comp hLimH).eventually hOpen).mono
    (fun _ hz => le_of_lt hz)

end
end Nuttall.DeficitII
