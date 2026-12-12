import Nuttall.DeficitICauchyCommonTipRowBound
import Nuttall.DeficitISzegoPhysicalTube

/-! Actual local source adapter for a joined cut and vertical ray. At the
upper endpoint set Y to the constant physical abscissa and K to zero;
at the lower endpoint do this for X and J. No derivative across the
join, bank distance, or vanishing of the numerator is required. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoPhysicalTube
open scoped Interval Topology
noncomputable section

/-- A local disk contains both pieces and the target. The two *outer*
heights stay a fixed distance from the target height. For fixed analytic
density F this gives a uniform bound all the way to the common tip. -/
theorem commonTip_weighted_graph_row_bound_of_chart
    {a c b η R D G M₁ M₂ : ℝ} {o w : ℂ}
    {X Y J K : ℝ → ℝ} {F : ℂ → ℂ}
    (hac : a ≤ c) (hcb : c ≤ b) (hjoin : X c = Y c)
    (hη : 0 < η) (hHeight₁ : a+η ≤ w.im) (hHeight₂ : w.im+η ≤ b)
    (hw : w ∈ ball o R)
    (hX : ContinuousOn X (Icc a c)) (hY : ContinuousOn Y (Icc c b))
    (hDX : ∀ t ∈ Ioo a c, HasDerivAt X (J t) t)
    (hDY : ∀ t ∈ Ioo c b, HasDerivAt Y (K t) t)
    (hJ : IntervalIntegrable (fun t => (J t:ℂ)+I) volume a c)
    (hK : IntervalIntegrable (fun t => (K t:ℂ)+I) volume c b)
    (hM₁ : ∀ t ∈ Icc a c, ‖(J t:ℂ)+I‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Icc c b, ‖(K t:ℂ)+I‖ ≤ M₂)
    (hXball : ∀ t ∈ Icc a c, cartPoint (X t) t ∈ ball o R)
    (hYball : ∀ t ∈ Icc c b, cartPoint (Y t) t ∈ ball o R)
    (hOff : w ∉ (fun t => cartPoint (X t) t) '' Icc a c ∪
      (fun t => cartPoint (Y t) t) '' Icc c b)
    (hF : DifferentiableOn ℂ F (ball o R))
    (hDeriv : ∀ z ∈ ball o R, ‖deriv F z‖ ≤ D)
    (hG : ‖F w‖ ≤ G) :
    let Λ := max |Real.log η| |Real.log (2*R)|+Real.pi
    ‖(∫ t in a..c, ((J t:ℂ)+I)*(F (cartPoint (X t) t)/(cartPoint (X t) t-w))) +
       (∫ t in c..b, ((K t:ℂ)+I)*(F (cartPoint (Y t) t)/(cartPoint (Y t) t-w)))‖ ≤
      (M₁*D)*(c-a)+(M₂*D)*(b-c)+G*(Λ+Λ) := by
  intro Λ
  have hXoff (hy : w.im ∈ Icc a c) : X w.im ≠ w.re := by
    intro h
    apply hOff
    left
    exact ⟨w.im,hy,Complex.ext (by simpa only [cartPoint_re] using h) (by simp only [cartPoint_im])⟩
  have hYoff (hy : w.im ∈ Icc c b) : Y w.im ≠ w.re := by
    intro h
    apply hOff
    right
    exact ⟨w.im,hy,Complex.ext (by simpa only [cartPoint_re] using h) (by simp only [cartPoint_im])⟩
  have hDA : DifferentiableOn ℂ (dslope F w) (ball o R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr hF
  have hDval {z : ℂ} (hz : z ∈ ball o R) : ‖dslope F w z‖ ≤ D :=
    dslope_norm_le_on_convex (convex_ball o R)
      (fun z hz => hF.differentiableAt (isOpen_ball.mem_nhds hz)) hDeriv hw hz
  have hCont {g : ℝ → ℝ} {lo hi : ℝ} (hg : ContinuousOn g (Icc lo hi)) :
      ContinuousOn (fun t => cartPoint (g t) t) (Icc lo hi) := by
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hg).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hCX : ContinuousOn (fun t => dslope F w (cartPoint (X t) t)) (Icc a c) :=
    hDA.continuousOn.comp (hCont hX) hXball
  have hCY : ContinuousOn (fun t => dslope F w (cartPoint (Y t) t)) (Icc c b) :=
    hDA.continuousOn.comp (hCont hY) hYball
  have hMX (t : ℝ) (ht : t ∈ uIoc a c) : ‖((J t:ℂ)+I)*dslope F w (cartPoint (X t) t)‖ ≤ M₁*D := by
    have ht' : t ∈ Icc a c := by
      have h := uIoc_subset_uIcc ht
      rwa [uIcc_of_le hac] at h
    rw [norm_mul]
    exact mul_le_mul (hM₁ t ht') (hDval (hXball t ht')) (norm_nonneg _) ((norm_nonneg _).trans (hM₁ t ht'))
  have hMY (t : ℝ) (ht : t ∈ uIoc c b) : ‖((K t:ℂ)+I)*dslope F w (cartPoint (Y t) t)‖ ≤ M₂*D := by
    have ht' : t ∈ Icc c b := by
      have h := uIoc_subset_uIcc ht
      rwa [uIcc_of_le hcb] at h
    rw [norm_mul]
    exact mul_le_mul (hM₂ t ht') (hDval (hYball t ht')) (norm_nonneg _) ((norm_nonneg _).trans (hM₂ t ht'))
  have hLog {p : ℂ} (hp : p ∈ ball o R) (hHeight : η ≤ |(p-w).im|)
      {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : ‖log (σ*(p-w))‖ ≤ Λ := by
    have hn : ‖σ‖ = 1 := by rcases hσ with rfl|rfl <;> simp
    have hlo : η ≤ ‖p-w‖ := hHeight.trans (Complex.abs_im_le_norm _)
    have hp' : ‖p-o‖ < R := by simpa only [mem_ball,dist_eq_norm] using hp
    have hw' : ‖w-o‖ < R := by simpa only [mem_ball,dist_eq_norm] using hw
    have hhi : ‖p-w‖ ≤ 2*R := by
      have H := norm_sub_le (p-o) (w-o)
      rw [sub_sub_sub_cancel_right] at H
      linarith only [H,hp',hw']
    exact principalLog_norm_le_on_annulus hη
      (by simpa only [norm_mul,hn,one_mul] using hlo)
      (by simpa only [norm_mul,hn,one_mul] using hhi)
  have hA : η ≤ |(cartPoint (X a) a-w).im| := by
    rw [Complex.sub_im,cartPoint_im,abs_of_nonpos (by linarith only [hη,hHeight₁])]
    linarith only [hHeight₁]
  have hB : η ≤ |(cartPoint (Y b) b-w).im| := by
    rw [Complex.sub_im,cartPoint_im,abs_of_nonneg (by linarith only [hη,hHeight₂])]
    linarith only [hHeight₂]
  apply commonTip_weighted_graph_row_bound hac hcb hjoin hX hY hDX hDY hJ hK hXoff hYoff hCX hCY hMX hMY hG
  intro σ hσ
  exact add_le_add (hLog (hXball a ⟨le_rfl,hac⟩) hA hσ) (hLog (hYball b ⟨hcb,le_rfl⟩) hB hσ)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.commonTip_weighted_graph_row_bound_of_chart
