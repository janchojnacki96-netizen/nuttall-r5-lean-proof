import Nuttall.DeficitIIFirstModeRealCapFromSelectedMiddleBand
import Nuttall.DeficitIIFirstModeFixedSquareFromContinuousWalls

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation CurvedRoot
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalCutClearance PhysicalPhaseAdapter HomogeneousRow
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Fixed-square calendar caps for the literal first-mode row. The
physical real band supplies the entire zero-height case. At nonzero
marks one passes the corresponding nonreal cap on the same row. -/
theorem firstMode_fixed_square_calendar_caps_with_real_band
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (c : Fin p → ℂ)
    {a b u h R lam d ε Xr ρ L η B Gcap T S : ℝ} {χ χ₂ : ℝ → ℝ}
    {W : Set ℂ}
    {FU₁ FU₂ ZU₁ FL₁ FL₂ ZL₁ : ℂ → ℂ}
    (DU : Chart stop.Q (stop.E true).chart.tip (stop.F true) FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1)
    (DL : Chart stop.Q (stop.E false).chart.tip (stop.F false) FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1))
    (hCenter : ∀ tip, (stop.E tip).chart.tip.im = if tip then b else -b)
    (hRadius : ∀ tip, (stop.E tip).ρ = ρ)
    (hDepth : stop.Q.V*stop.Q.S ≤ b) (hρb : ρ < b) (hρ : 0 < ρ) (hS : ρ < S)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0-ρ)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hCal : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hLeft : a < χ 0-ρ) (hFrameL : -T < χ 0-ρ) (hFrameR : χ 0+ρ < T)
    (hχ₁ : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {n : ℕ} (Y : Fin (n+2) → ℝ)
    (w : ℂ) (hw : ∀ i, Y i ≠ w.im) (j : Fin 2) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let flux := fun y => graphHorizontal (fun z : ℂ => (H z).ofLp j/(z-w)) y (-T) T
    (∀ i : Fin (n+2), Y i ≠ 0 →
      Tendsto (fun t : ℝ => ∫ x in (-T)..T, (H (cartPoint x t)).ofLp j/(cartPoint x t-w))
        (𝓝 (Y i)) (𝓝 (∫ x in (-T)..T, (H (cartPoint x (Y i))).ofLp j/(cartPoint x (Y i)-w)))) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => flux (Y i.castSucc+δ))
      (𝓝[>] (0:ℝ)) (𝓝 (flux (Y i.castSucc)))) ∧
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => flux (Y i.succ-δ))
      (𝓝[>] (0:ℝ)) (𝓝 (flux (Y i.succ)))) := by
  intro ell H flux hNonreal
  have hAll (i : Fin (n+2)) : Tendsto flux (𝓝 (Y i)) (𝓝 (flux (Y i))) := by
    by_cases h0 : Y i = 0
    · have hPole : w.im ≠ 0 := fun he => hw i (h0.trans he.symm)
      rw [h0]
      exact (firstMode_stopped_H_real_cap_of_selected_middle_band stop c DU DL hCenter hRadius
        hDepth hρb hρ hS hu hh hd hCross haPhys hb₂ hDegree hCal hLeft hFrameL hFrameR
        hχ₁ hχ₁C hχ₂ HS hI w hPole j).2
    · have hFlux (y : ℝ) : flux y =
          ∫ x in (-T)..T, (H (cartPoint x y)).ofLp j/(cartPoint x y-w) := by
        unfold flux graphHorizontal
        apply intervalIntegral.integral_congr
        intro x _
        simp only [cartPoint,mul_comm Complex.I]
      have hEq : flux = fun t : ℝ =>
          ∫ x in (-T)..T, (H (cartPoint x t)).ofLp j/(cartPoint x t-w) :=
        funext hFlux
      rw [hEq]
      exact hNonreal i h0
  constructor
  · intro i
    have hs : Continuous (fun δ : ℝ => Y i.castSucc+δ) := by fun_prop
    have hS' : Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝[>] (0:ℝ)) (𝓝 (Y i.castSucc)) := by
      simpa only [add_zero] using (hs.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hAll i.castSucc).comp hS'
  · intro i
    have hs : Continuous (fun δ : ℝ => Y i.succ-δ) := by fun_prop
    have hS' : Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝[>] (0:ℝ)) (𝓝 (Y i.succ)) := by
      simpa only [sub_zero] using (hs.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hAll i.succ).comp hS'

end
end Nuttall.DeficitII
