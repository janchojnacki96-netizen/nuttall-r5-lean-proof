import Nuttall.DeficitIMellinActualUnopenedRowAnalytic
import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitIActualFramingExponentialAnalytic
import Nuttall.DeficitIActualLeftRealFrameRoot

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The neighboring outside panel's literal unopened row is
analytic throughout its closed trimmed domain, including its true
lip bank and points at height zero. No evaluation-point Mellin guard is inserted at a far-left
panel; the Y₂ source itself retains its actual Mellin normalization. -/
theorem actual_mellin_middle_exterior_none_analytic_on_panel_across_real
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (haPhys : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (hb : 0<b) (hρ : 0<ρ)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticOnNhd ℂ (fun z => H z j)
      {z : ℂ | z.im∈Icc α β ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re)} := by
  intro ε d H hdEq hClearA hg j z hz
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have ha : z.im∈Ioo (-b) b := by
    have H := hY hz.1
    exact ⟨by linarith only [H.1,hρ],by linarith only [H.2,hρ]⟩
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hNe : z.re≠χ z.im := by
    intro e
    rcases hz.2 with h | h <;> rw [e] at h <;> linarith only [h,hρ]
  have hCut : z∉curvedCut b χ := fun e => hNe e.2
  have hOff : z∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (h|h)
    · exact hCut h
    · rcases h.2 with e|e
      · exact (not_le_of_gt ha.1) e
      · exact (not_le_of_gt ha.2) e
  have hE : AnalyticAt ℂ (fun w => Complex.exp ((q:ℂ)*
      (localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))-ell/2))) z := by
    by_cases hIm : z.im=0
    · have hT : AnalyticAt ℂ (curvedRoot a b χ) z :=
        curvedRoot_holomorphic hb hχ hEnds.1 hEnds.2 hRight z hCut
      by_cases hPos : 0<z.re
      · have hTip (y : ℝ) (hy : y≠0) : z≠cartPoint a y := by
          intro he
          exact hy (by simpa only [cartPoint_im, hIm] using (congrArg Complex.im he).symm)
        have hSq : (curvedRoot a b χ z)^2=(z-(a:ℂ))^2+(b:ℂ)^2 := by
          rw [curvedRoot_square (hTip b hb.ne') (hTip (-b) (neg_ne_zero.mpr hb.ne'))]
          unfold cartPoint
          simp only [Complex.ofReal_neg]
          linear_combination -((b:ℂ)^2)*Complex.I_sq
        exact actual_exp_physical_gauge_analyticAt_of_pos_real_part ell
          hu hh hPos haPhys hb₂ hDegree hT hSq
      · have hA : 0<a := by
          by_contra! ha0
          have hh0 := mul_nonpos_of_nonneg_of_nonpos hd.le ha0
          linarith only [hh0,hClearA]
        have hzLeft : z.re<a := (le_of_not_gt hPos).trans_lt hA
        have hReal : (z.re:ℂ)=z := by
          apply Complex.ext
          · exact Complex.ofReal_re _
          · simpa only [Complex.ofReal_im, hIm]
        have hGuard := actual_left_real_frame_rootSheet_guards (χ:=χ) hb hu hzLeft
        change rootSheet a u (z.re:ℂ) (curvedRoot a b χ (z.re:ℂ))≠0 ∧
          1-rootSheet a u (z.re:ℂ) (curvedRoot a b χ (z.re:ℂ))∈Complex.slitPlane at hGuard
        rw [hReal] at hGuard
        exact actual_exp_physical_gauge_analyticAt_of_sheet_guard ell hDegree hT hGuard.1 hGuard.2
    · have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut (u:=u) (h:=h) (R:=R) (lam:=lam)
        (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hCut hIm).1
      exact (analyticAt_const.mul (hG.sub analyticAt_const)).cexp
  have hS := actual_mellin_unopened_row_entry_analyticAt_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hb hχ hEnds (fun t ht => (hRight t ht).le)
    hOff ell hClearA hE hg
  have HS' : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have HT' : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ.le HT' HS' hCut
  change AnalyticAt ℂ (fun z => (physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
    ᵥ* physicalMellinOuterModelInv a b d χ z) j) z
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_exterior_none_analytic_on_panel_across_real
