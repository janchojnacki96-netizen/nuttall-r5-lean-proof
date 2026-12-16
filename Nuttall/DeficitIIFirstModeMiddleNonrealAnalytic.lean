import Nuttall.DeficitIIFirstModeMiddleFixedRaw
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- Strict middle analyticity at nonreal points is independent of the
integer phase degree. In particular this applies when the CD row
length is one larger than that degree. -/
theorem firstMode_stopped_H_middle_analyticAt_nonreal
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hd : 0 < d) (hIm : w.im ≠ 0)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hMid : w.im ∈ Ioo (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true)) (j : Fin 2) :
    let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    let tag := openedGraphLipRegion (G false) (G true) χ w
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    (tag ≠ none → w ∈ firstModeLogDomain d) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro G tag hL hR hχ h₀ h₁ h₂ hDomain
  have hEq : ∀ᶠ z : ℂ in 𝓝 w, firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z =
      firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z :=
    firstMode_stopped_H_middle_eventually_fixed_raw stop q p a b u h R lam d ε ρ χ c ell
      hDisk hMid hL hR hχ h₀ h₁ h₂
  have hRaw : AnalyticAt ℂ (fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z).ofLp j) w := by
    have hD : tag = none ∨ w ∈ firstModeLogDomain d := by
      by_cases hn : tag = none
      · exact Or.inl hn
      · exact Or.inr (hDomain hn)
    exact firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell tag hI hoff hIm hD j
  apply hRaw.congr
  exact hEq.mono fun z hz => congrArg (fun y => y.ofLp j) hz.symm

end
end Nuttall.DeficitII
