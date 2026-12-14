import Nuttall.DeficitICauchyActualStoppedHRealMiddleBand
import Nuttall.DeficitIIFirstModeRealMiddleHorizontalFlux

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation CurvedRoot
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalCutClearance PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 2600000 in
/-- The selected real middle band supplies all domain conditions for
the first-mode zero-height Cauchy flux. The entire opened part lies
within the same physical logarithm tube; no point on a rail is changed. -/
theorem firstMode_stopped_H_real_cap_of_selected_middle_band
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (c : Fin p → ℂ)
    {a b u h R lam d ε Xr ρ L η B Gcap frameL frameR S : ℝ} {χ χ₂ : ℝ → ℝ}
    {W : Set ℂ}
    {FU₁ FU₂ ZU₁ FL₁ FL₂ ZL₁ : ℂ → ℂ}
    (DU : Chart stop.Q (stop.E true).chart.tip (stop.F true) FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1)
    (DL : Chart stop.Q (stop.E false).chart.tip (stop.F false) FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1))
    (hCenter : ∀ tip, (stop.E tip).chart.tip.im = if tip then b else -b)
    (hRadius : ∀ tip, (stop.E tip).ρ = ρ)
    (hDepth : stop.Q.V*stop.Q.S ≤ b) (hρb : ρ < b) (hρ : 0 < ρ) (hS : ρ < S)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (ha : 0 < a)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hCal : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hLeft : a < χ 0-ρ) (hFrameL : frameL < χ 0-ρ) (hFrameR : χ 0+ρ < frameR)
    (hχ₁ : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (w : ℂ) (hw : w.im ≠ 0) (j : Fin 2) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let Fw := fun z : ℂ => (H z).ofLp j/(z-w)
    (∀ᶠ y : ℝ in 𝓝 0, IntervalIntegrable
      (fun x : ℝ => Fw ((x:ℂ)+(y:ℂ)*I)) volume frameL frameR) ∧
    Tendsto (fun y => graphHorizontal Fw y frameL frameR) (𝓝 0)
      (𝓝 (graphHorizontal Fw 0 frameL frameR)) := by
  intro ell H Fw
  have hb : 0 < b := hρ.trans hρb
  have hχ0 := (HS.graph.graph_cont 0 ⟨(neg_lt_zero.mpr hb).le,hb.le⟩).continuousAt
    (Icc_mem_nhds (neg_lt_zero.mpr hb) hb)
  obtain ⟨e,he,hMid,hBand,hRail,hPole⟩ := d8ActualStoppedH_exists_real_middle_flux_band
    stop.E stop.Q DU DL (hCenter true) (hCenter false) hDepth hρb hχ0 hLeft hFrameL hFrameR hw
  have hDom (z : ℂ) (hz : z.im ∈ Icc (-e) e) (hlo : χ z.im-ρ ≤ z.re)
      (hhi : z.re ≤ χ z.im+ρ) : z ∈ firstModeLogDomain d := by
    have hY : z.im ∈ Ioo (-b+ρ) (b-ρ) := by simpa only [if_pos rfl] using hBand hz
    have hIoo : z.im ∈ Ioo (-b) b := ⟨by linarith only [hY.1,hρ],by linarith only [hY.2,hρ]⟩
    let k := cartPoint (χ z.im) z.im
    have hk : k ∈ curvedCut b χ := by
      change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
      simp only [k,cartPoint_re,cartPoint_im]
      exact ⟨Ioo_subset_Icc_self hIoo,True.intro⟩
    have hEq : z-k = ((z.re-χ z.im:ℝ):ℂ) := by
      apply Complex.ext <;> simp [k,Complex.sub_re,Complex.sub_im,cartPoint_im,cartPoint_re]
    have hDist : infDist z (curvedCut b χ) ≤ ρ := by
      have hh := infDist_le_dist_of_mem (x:=z) hk
      rw [dist_eq_norm,hEq,Complex.norm_real,Real.norm_eq_abs] at hh
      exact hh.trans (abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩)
    exact HS.tube_subset (show z ∈ physicalCutTube (curvedCut b χ) S from hDist.trans_lt hS)
  obtain ⟨hInt,hLim⟩ := firstMode_stopped_H_real_middle_horizontal_flux_tendsto
    stop c hu hh hd ha hρ ⟨neg_lt_zero.mpr he,he⟩ haPhys hb₂ hDegree hCal hBand hCenter
    hRadius hMid (fun y hy => (hRail y hy).1) (fun y hy => (hRail y hy).2.1)
    (fun y hy => (hRail y hy).2.2) hχ₁ hχ₁C hχ₂ HS hDom hI w hPole j
  have hEv : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Ioo (-e) e := Ioo_mem_nhds (neg_lt_zero.mpr he) he
  exact ⟨hEv.mono hInt,hLim⟩

end
end Nuttall.DeficitII
