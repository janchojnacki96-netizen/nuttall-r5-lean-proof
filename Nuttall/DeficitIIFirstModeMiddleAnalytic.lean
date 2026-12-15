import Nuttall.DeficitIIFirstModeMiddleFixedRaw
import Nuttall.DeficitIIFirstModeRealOuterNoneAnalytic
import Nuttall.DeficitIIFirstModeRealOpenedExteriorAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- At every regular strict middle point off the original source and
the two opened rails, the actual stopped first-mode row is analytic.
The log-domain guard applies only to the opened branch. -/
theorem firstMode_stopped_H_middle_analyticAt
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : w.im = 0 → 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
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
    (tag ≠ none → w.im = 0 → 0 < w.re) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro G tag hL hR hχ h₀ h₁ h₂ hDomain hPositive
  have hEq : ∀ᶠ z : ℂ in 𝓝 w, firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z =
      firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z :=
    firstMode_stopped_H_middle_eventually_fixed_raw stop q p a b u h R lam d ε ρ χ c ell
      hDisk hMid hL hR hχ h₀ h₁ h₂
  have hRaw : AnalyticAt ℂ (fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z).ofLp j) w := by
    by_cases hIm : w.im = 0
    · by_cases hNone : tag = none
      · rw [hNone]
        have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
        have hCut : w ∉ curvedCut b χ := by
          intro h
          apply hoff
          rw [physicalMomentPoint_range_eq hEnds]
          exact Or.inl h
        have hE := firstMode_outer_exponential_analyticAt_real_off_cut
          (h:=h) (R:=R) (lam:=lam) (ε:=ε) hu hh (hCross hIm) haPhys hb₂ hDegree
          HS.graph.height_pos HS.graph.graph_cont hEnds
          (fun y hy => (HS.graph.graph_value y hy).1) hIm hCut ell
        exact firstMode_lipRawRow_none_analyticAt_of_exponential HS c ell hI hoff hE j
      · cases hTag : tag with
        | none => exact (hNone hTag).elim
        | some side =>
          exact firstMode_lipRawRow_open_analyticAt_real (h:=h) (R:=R) (lam:=lam) (ε:=ε)
            hu hh hd (hCross hIm) haPhys hb₂ hDegree HS c ell hI hIm hoff
            (hPositive hNone hIm) (hDomain hNone) side j
    · have hD : tag = none ∨ w ∈ firstModeLogDomain d := by
        by_cases hn : tag = none
        · exact Or.inl hn
        · exact Or.inr (hDomain hn)
      exact firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        HS hd hu c ell tag hI hoff hIm hD j
  apply hRaw.congr
  exact hEq.mono fun z hz => congrArg (fun y => y.ofLp j) hz.symm

end
end Nuttall.DeficitII
