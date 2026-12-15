import Nuttall.DeficitIActualStoppedHSeamOrdinaryRawBank
import Nuttall.DeficitIIFirstModeMiddleFixedRaw
import Nuttall.DeficitIIFirstModeRealOuterNoneAnalytic
import Nuttall.DeficitIIFirstModeRealOpenedExteriorAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- Across a physical splice, transfer the exact shifted label to the literal first-mode row. The three abscissae are excluded before lifting the label to a whole neighborhood. -/
theorem firstMode_stopped_H_seam_analyticAt
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : w.im = 0 → 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (j : Fin 2) :
    let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    let tag := openedGraphLipRegion (G false) (G true) χ w
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      G false y = χ y+l ∧ G true y = χ y+r ∧
      ∀ e : ℝ, e ≠ l → e ≠ 0 → e ≠ r → let z := shiftedPoint χ y e
        (∀ tip : Bool, (stop.E tip).ρ ≤ ‖z-(stop.E tip).chart.tip‖) →
        d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z =
          openedGraphLipRegion (G false) (G true) χ z) →
    (tag ≠ none → w ∈ firstModeLogDomain d) →
    (tag ≠ none → w.im = 0 → 0 < w.re) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro G tag hL hR hχ h₀ h₁ h₂ hSeam hDomain hPositive
  have hLabel := d8ActualStoppedOuterLensLabel_eventually_fixed_seam
    stop.E stop.Q stop.F ρ χ hDisk hL hR hχ h₀ h₁ h₂ hSeam
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  have hEq : ∀ᶠ z : ℂ in 𝓝 w, firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z =
      firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z := by
    filter_upwards [hLabel,hD false,hD true] with z hz h0 h1
    have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
      cases t
      · exact h0.le
      · exact h1.le
    rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDz,hz]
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
