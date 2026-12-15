import Nuttall.DeficitIIFirstModeRealCrossingRoot
import Nuttall.DeficitIIFirstModeStoppedOuterNoneAnalytic
import Nuttall.DeficitIActualFramingExponentialAnalytic
import Nuttall.DeficitIActualLeftRealFrameRoot
import Nuttall.DeficitIPhysicalCurvedGOffCut

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 2200000 in
/-- The actual outer exponential is holomorphic at physical real
points off the old cut. On the nonpositive real side use the
integer gauge and the guarded left root, not a principal-log limit. -/
theorem firstMode_outer_exponential_analyticAt_real_off_cut
    {q p : ℕ} {a b u h R lam ε : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hIm : w.im = 0) (hCut : w ∉ curvedCut b χ) (ell : ℂ) :
    AnalyticAt ℂ (fun z =>
      physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell z) w := by
  change AnalyticAt ℂ (fun z => Complex.exp ((q:ℂ)*
    (localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))-ell/2))) w
  have hT : AnalyticAt ℂ (curvedRoot a b χ) w :=
    curvedRoot_holomorphic hb hχ hEnds.1 hEnds.2 hRight w hCut
  by_cases hPos : 0 < w.re
  · have hTip (y : ℝ) (hy : y ≠ 0) : w ≠ cartPoint a y := by
      intro he
      exact hy (by simpa only [cartPoint_im,hIm] using (congrArg Complex.im he).symm)
    have hSq : (curvedRoot a b χ w)^2 = (w-(a:ℂ))^2+(b:ℂ)^2 := by
      rw [curvedRoot_square (hTip b hb.ne') (hTip (-b) (neg_ne_zero.mpr hb.ne'))]
      unfold cartPoint
      simp only [Complex.ofReal_neg]
      linear_combination -((b:ℂ)^2)*Complex.I_sq
    exact actual_exp_physical_gauge_analyticAt_of_pos_real_part ell
      hu hh hPos haPhys hb₂ hDegree hT hSq
  · have hL : w.re < χ 0 := (le_of_not_gt hPos).trans_lt hCross
    have hReal : (w.re:ℂ) = w := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · simpa only [Complex.ofReal_im,hIm]
    have hG := firstMode_real_left_sheet_guards (χ:=χ) hb hu hχ hEnds hRight hL
    change rootSheet a u (w.re:ℂ) (curvedRoot a b χ (w.re:ℂ)) ≠ 0 ∧
      1-rootSheet a u (w.re:ℂ) (curvedRoot a b χ (w.re:ℂ)) ∈ Complex.slitPlane at hG
    rw [hReal] at hG
    exact actual_exp_physical_gauge_analyticAt_of_sheet_guard ell hDegree hT hG.1 hG.2

/-- The selected exterior none row is analytic through the real level
away from the old source, on the same stopped geometry. -/
theorem firstMode_stopped_H_outer_none_analyticAt_real
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hIm : w.im = 0) (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hLabel : ∀ᶠ z : ℂ in 𝓝 w, d8ActualStoppedOuterLensLabel stop.E stop.Q (ε^8) stop.F χ z = none)
    (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell z).ofLp j) w := by
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hCut : w ∉ curvedCut b χ := by
    intro hz
    apply hoff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz
  have hE := firstMode_outer_exponential_analyticAt_real_off_cut
    (R:=R) (ε:=ε) hu hh hCross haPhys hb₂ hDegree HS.graph.height_pos HS.graph.graph_cont hEnds
    (fun y hy => (HS.graph.graph_value y hy).1) hIm hCut ell
  exact firstModeStoppedH_outer_none_analyticAt stop HS c ell hI hoff hE hDisk hLabel j

end
end Nuttall.DeficitII
