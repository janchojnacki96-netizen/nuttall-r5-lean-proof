import Nuttall.DeficitIIFirstModeRealOuterNoneAnalytic
import Nuttall.DeficitIIFirstModeSignedKBankGauges

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The literal lens multiplier is analytic through the real level in
its physical weight-log domain off the old cut. Use the ratio of
the two exact integer gauges; no analytic logarithm of the phase
itself is required at the target. -/
theorem firstMode_lens_coefficient_analyticAt_real
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hIm : w.im = 0) (hCut : w ∉ curvedCut b χ) (hPos : 0 < w.re)
    (hDom : w ∈ firstModeLogDomain d) (ell : ℂ) (label : Option Bool) :
    AnalyticAt ℂ (fun z =>
      physicalSLensCoefficient label q (firstModePrefactor d z)
        (phaseWithRoot a u h R lam ε z (curvedRoot a b χ z))) w := by
  let T := curvedRoot a b χ
  let f := firstModePrefactor d
  let g := fun z s => Complex.exp ((q:ℂ)*
    (localG u h R lam ε z (rootSheet a u z s)-ell/2))
  have hb := HS.graph.height_pos
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hT : AnalyticAt ℂ T w :=
    curvedRoot_holomorphic hb HS.graph.graph_cont hEnds.1 hEnds.2
      (fun y hy => (HS.graph.graph_value y hy).1) w hCut
  have hTip (y : ℝ) (hy : y ≠ 0) : w ≠ cartPoint a y := by
    intro he
    exact hy (by simpa only [cartPoint_im,hIm] using (congrArg Complex.im he).symm)
  have hSq : (T w)^2 = (w-(a:ℂ))^2+(b:ℂ)^2 := by
    change (curvedRoot a b χ w)^2 = _
    rw [curvedRoot_square (hTip b hb.ne') (hTip (-b) (neg_ne_zero.mpr hb.ne'))]
    unfold cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have hG : AnalyticAt ℂ (fun z => g z (T z)) w :=
    actual_exp_physical_gauge_analyticAt_of_pos_real_part ell hu hh hPos haPhys hb₂ hDegree hT hSq
  have hG' : AnalyticAt ℂ (fun z => g z (-T z)) w :=
    actual_exp_physical_gauge_analyticAt_of_pos_real_part ell hu hh hPos haPhys hb₂ hDegree hT.neg
      (by simpa only [neg_sq] using hSq)
  have hg₀ : g w (T w) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hrat,hgam⟩ := firstMode_factors_analyticAt hd hDom.1
  have hf : AnalyticAt ℂ f w := by
    unfold f firstModePrefactor
    exact (((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) w).cpow
      analyticAt_const hDom.1).mul hrat).mul hgam
  have hf₀ : f w ≠ 0 := by
    change firstModePrefactor d w ≠ 0
    rw [←exp_firstModeLog hDom]
    exact Complex.exp_ne_zero _
  let β := fun z => (f z)⁻¹ *
    Complex.exp (-((q:ℂ)*phaseWithRoot a u h R lam ε z (T z)))
  have hβ : AnalyticAt ℂ β w := by
    have he : β = fun z => (f z)⁻¹*(g z (-T z)/g z (T z)) := by
      funext z
      unfold β g phaseWithRoot
      congr 1
      rw [←Complex.exp_sub]
      congr 1
      ring
    rw [he]
    exact (hf.inv hf₀).mul (hG'.div hG hg₀)
  cases label with
  | none => exact analyticAt_const
  | some tip =>
      cases tip
      · exact hβ
      · change AnalyticAt ℂ (fun z => -β z) w
        exact hβ.neg

end
end Nuttall.DeficitII
