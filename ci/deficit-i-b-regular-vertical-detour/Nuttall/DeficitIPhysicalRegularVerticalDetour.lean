import Nuttall.DeficitICauchyFiniteFaceFlux
import Nuttall.DeficitITruncatedDeformation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual three nonphysical sides of the right detour are separated
from its regular vertical target. Their integrals have a single ordinary
value there; the sides of the true source play no role in this lemma. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation
open scoped Topology Interval
noncomputable section

private theorem regular_detour_path_continuous
    {F Z : ℂ → ℂ} {A B : ℝ} {w₀ : ℂ} {d : ℝ}
    (hZ : Continuous (fun x : ℝ => Z (x:ℂ)))
    (hF : ContinuousOn (fun x : ℝ => F (Z (x:ℂ))) (uIcc A B))
    (hd : 0 < d) (hGap : ∀ x ∈ uIcc A B, d ≤ ‖Z (x:ℂ)-w₀‖) :
    ContinuousAt (fun w : ℂ =>
      ∫ x in A..B, F (Z (x:ℂ))/(Z (x:ℂ)-w)) w₀ := by
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF
  have hNear : ball w₀ (d/2) ∈ 𝓝 w₀ := ball_mem_nhds w₀ (by positivity)
  have hDen (w : ℂ) (hw : w ∈ ball w₀ (d/2)) (x : ℝ) (hx : x ∈ uIcc A B) :
      d/2 ≤ ‖Z (x:ℂ)-w‖ := by
    have hTri : ‖Z (x:ℂ)-w₀‖ ≤ ‖Z (x:ℂ)-w‖ + ‖w-w₀‖ := by
      have h := dist_triangle (Z (x:ℂ)) w w₀
      simpa only [dist_eq_norm] using h
    rw [mem_ball,dist_eq_norm] at hw
    linarith [hGap x hx]
  have hNZ (w : ℂ) (hw : w ∈ ball w₀ (d/2)) (x : ℝ) (hx : x ∈ uIcc A B) :
      Z (x:ℂ)-w ≠ 0 := by
    intro h
    have H := hDen w hw x hx
    rw [h,norm_zero] at H
    linarith
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ : ℝ => M/(d/2)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hNear] with w hw
    have hi : ContinuousOn (fun x : ℝ => F (Z (x:ℂ))/(Z (x:ℂ)-w)) (uIcc A B) :=
      hF.div (hZ.sub continuous_const).continuousOn (hNZ w hw)
    exact (hi.integrableOn_uIcc.mono_set uIoc_subset_uIcc).aestronglyMeasurable
  · filter_upwards [hNear] with w hw
    exact Eventually.of_forall fun x hx => by
      have hx' := uIoc_subset_uIcc hx
      rw [norm_div]
      calc
        _ ≤ ‖F (Z (x:ℂ))‖/(d/2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hDen w hw x hx')
        _ ≤ _ := div_le_div_of_nonneg_right (hM x hx') (by positivity)
  · exact Eventually.of_forall fun x hx =>
      continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (hNZ w₀ (mem_ball_self (by positivity)) x (uIoc_subset_uIcc hx))

theorem physical_regular_vertical_detour_continuous
    {a c η δ : ℝ} {F : ℂ → ℂ} {U : Set ℂ}
    (hη : 0 < η) (hδ : 0 < δ) (hF : ContinuousOn F U)
    (hBox : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧ z.re ∈ Icc a (a+δ)} ⊆ U) :
    ContinuousAt (fun w : ℂ => (2*(Real.pi:ℂ)*I)⁻¹*
      (graphHorizontal (fun z => F z/(z-w)) (c-η) a (a+δ) -
       graphHorizontal (fun z => F z/(z-w)) (c+η) a (a+δ) +
       graphUpward (fun z => F z/(z-w)) (c-η) (c+η) (fun _ => a+δ) (fun _ => 0)))
      (cartPoint a c) := by
  let w₀ := cartPoint a c
  have hX : a ≤ a+δ := by linarith
  have hY : c-η ≤ c+η := by linarith
  have hH (y : ℝ) (hy : y ∈ Icc (c-η) (c+η)) (hg : η ≤ |y-c|) :
      ContinuousAt (fun w : ℂ =>
        graphHorizontal (fun z => F z/(z-w)) y a (a+δ)) w₀ := by
    let Z : ℂ → ℂ := fun x => x+(y:ℂ)*I
    have hC : Continuous (fun x : ℝ => Z (x:ℂ)) := by unfold Z; fun_prop
    have hC' : ContinuousOn (fun x : ℝ => F (Z (x:ℂ))) (uIcc a (a+δ)) :=
      hF.comp hC.continuousOn (fun x hx => by
        apply hBox
        rw [uIcc_of_le hX] at hx
        simpa [Z,Complex.mul_re,Complex.mul_im] using And.intro hy hx)
    have hGap (x : ℝ) (_ : x ∈ uIcc a (a+δ)) : η ≤ ‖Z (x:ℂ)-w₀‖ := by
      have H := abs_im_le_norm (Z (x:ℂ)-w₀)
      rw [sub_im, show (Z (x:ℂ)).im = y by simp [Z,Complex.mul_im],
        show w₀.im = c from cartPoint_im _ _] at H
      exact hg.trans H
    exact regular_detour_path_continuous hC hC' hη hGap
  have hBot := hH (c-η) ⟨le_rfl,hY⟩ (by rw [show c-η-c = -η by ring,abs_neg,abs_of_pos hη])
  have hTop := hH (c+η) ⟨hY,le_rfl⟩ (by rw [show c+η-c = η by ring,abs_of_pos hη])
  let Z : ℂ → ℂ := fun y => ((a+δ:ℝ):ℂ)+y*I
  have hC : Continuous (fun y : ℝ => Z (y:ℂ)) := by unfold Z; fun_prop
  have hC' : ContinuousOn (fun y : ℝ => F (Z (y:ℂ))) (uIcc (c-η) (c+η)) :=
    hF.comp hC.continuousOn (fun y hy => by
      apply hBox
      rw [uIcc_of_le hY] at hy
      simpa [Z,Complex.mul_re,Complex.mul_im] using
        And.intro hy (show a+δ ∈ Icc a (a+δ) from ⟨hX,le_rfl⟩))
  have hGap (x : ℝ) (_ : x ∈ uIcc (c-η) (c+η)) : δ ≤ ‖Z (x:ℂ)-w₀‖ := by
    have H := abs_re_le_norm (Z (x:ℂ)-w₀)
    rw [sub_re, show (Z (x:ℂ)).re = a+δ by simp [Z,Complex.mul_re],
      show w₀.re = a from cartPoint_re _ _,show a+δ-a = δ by ring,abs_of_pos hδ] at H
    exact H
  have hThree : ContinuousAt (fun w : ℂ =>
      graphUpward (fun z => F z/(z-w)) (c-η) (c+η) (fun _ => a+δ) (fun _ => 0)) w₀ := by
    have hv := regular_detour_path_continuous hC hC' hδ hGap
    have hcI : ContinuousAt (fun _ : ℂ => (I:ℂ)) w₀ := continuousAt_const
    have hI : ContinuousAt (fun w : ℂ => I*
        (∫ y in (c-η)..(c+η), F (Z (y:ℂ))/(Z (y:ℂ)-w))) w₀ := hcI.mul hv
    simpa [Z,graphUpward,intervalIntegral.integral_const_mul] using hI
  exact continuousAt_const.mul ((hBot.sub hTop).add hThree)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_regular_vertical_detour_continuous
