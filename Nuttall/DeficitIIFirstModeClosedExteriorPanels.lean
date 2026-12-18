import Nuttall.DeficitIIFirstModeRealOuterNoneAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The fixed unopened first-mode row extends across the real axis on
both closed exterior central panels, including their interface rails.
The fixed-row continuation avoids any assumption about the literal
selector at an interface of the stopped contour. -/
theorem firstMode_none_row_analytic_on_exterior_panels_across_real
    {q p : ℕ} {a b u h R lam d ε Xr L η B G ρ α β : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0) (haPhys : a = u-h)
    (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ)) (hρ : 0 < ρ)
    (hY : Icc α β ⊆ Ioo (-b) b)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (j : Fin 2) :
    AnalyticOnNhd ℂ (fun z =>
      (firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j)
      {z : ℂ | z.im ∈ Icc α β ∧ (z.re ≤ χ z.im-ρ ∨ χ z.im+ρ ≤ z.re)} := by
  intro z hz
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hNe : z.re ≠ χ z.im := by
    intro he
    rcases hz.2 with h | h <;> rw [he] at h <;> linarith only [h,hρ]
  have hCut : z ∉ curvedCut b χ := fun he => hNe he.2
  have hOff : z ∉ range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (hh | hh)
    · exact hCut hh
    · rcases hh.2 with h | h
      · exact (not_le_of_gt (hY hz.1).1) h
      · exact (not_le_of_gt (hY hz.1).2) h
  by_cases hIm : z.im = 0
  · have hE := firstMode_outer_exponential_analyticAt_real_off_cut (R:=R) (ε:=ε)
      hu hh hCross haPhys hb₂ hDegree HS.graph.height_pos HS.graph.graph_cont hEnds
      (fun y hy => (HS.graph.graph_value y hy).1) hIm hCut ell
    exact firstMode_lipRawRow_none_analyticAt_of_exponential HS c ell hI hOff hE j
  · exact firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell none hI hOff hIm (Or.inl rfl) j

end
end Nuttall.DeficitII
