import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIActualModelHorizontalAfterStopHeight

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensCommonCollar LensHorizontalOverlap

/-- The signed actual inward depth already grows with slope at least
my from the true tip to the common collar anchor, not merely after the
anchor. The same inverse and vertical jet are used on the entire
admitted model segment. -/
theorem LensCommonCollar.Chart.inward_axis_depth_from_tip
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ) {t : ℝ} (ht : t∈Icc 0 Q.S) :
    Q.my*t ≤ σ*(A.im-(Z (-(t:ℂ))).im) := by
  let g := fun x : ℝ => (-σ)*(Z (-(x:ℂ))).im
  have hp (x : ℝ) (hx : x∈Icc 0 t) : -(x:ℂ)∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hx.1] using hx.2.trans ht.2
  have hg (x : ℝ) (hx : x∈Icc 0 t) : HasDerivAt g (σ*(Z₁ (-(x:ℂ))).im) x := by
    have hc : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    have h := (D.inverse _ (hp x hx)).1.comp x hc.neg
    have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
    have h'' : HasDerivAt (fun y : ℝ => (Z (-(y:ℂ))).im) (-(Z₁ (-(x:ℂ))).im) x := by
      simpa only [Function.comp_def,Complex.imCLM_apply,Pi.neg_apply,mul_neg,mul_one,Complex.neg_im] using h'
    simpa only [g,neg_mul_neg] using h''.const_mul (-σ)
  have hD (x : ℝ) (hx : x∈interior (Icc 0 t)) : Q.my≤deriv g x := by
    have hx' : x∈Icc 0 t := interior_subset hx
    rw [(hg x hx').deriv]
    exact D.vertical (hp x hx')
  have h0 : (0:ℝ)∈Icc 0 t := ⟨le_rfl,ht.1⟩
  have htt : t∈Icc 0 t := ⟨ht.1,le_rfl⟩
  have h := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) hD
    (0:ℝ) h0 t htt ht.1
  calc
    Q.my*t = Q.my*(t-0) := by rw [sub_zero]
    _ ≤ g t-g 0 := h
    _ = _ := by dsimp only [g]; simp only [Complex.ofReal_zero,neg_zero,D.zero]; ring

/-- Exact actual seam depth from the native fixed-width stop. This
is the quantitative margin which keeps actual collar and turn
points in the strict endpoint-side selector. -/
theorem actual_stopped_lens_seam_depth_of_inward_tip
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (tip : Bool)
    {F F₁ F₂ Z₁ : ℂ→ℂ}
    (C : Chart Q (E tip).chart.tip F F₁ F₂ (E tip).chart.Z Z₁ (sideSign tip)) :
    Q.my*Q.t₀ ≤ sideSign tip*((E tip).chart.tip.im-d8ActualStoppedLensSeam E Q tip) := by
  have h := C.inward_axis_depth_from_tip (show Q.t₀∈Icc 0 Q.S from
    ⟨Q.t₀_pos.le,(Q.t₀_lt_t₁.trans Q.t₁_lt_S).le⟩)
  have hWidth : 0≤d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1.le
  have hConj : (starRingEnd ℂ) (-(Q.t₀:ℂ)) = -(Q.t₀:ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
        Complex.ofReal_re,Complex.ofReal_im,neg_zero]
  cases tip
  · simp only [d8ActualStoppedLensSeam,Bool.false_eq_true,if_false,sideSign,neg_one_mul] at h ⊢
    linarith only [h,hWidth]
  · simp only [d8ActualStoppedLensSeam,if_true,sideSign,one_mul,d8ConjugateChartFn,hConj,
      Complex.conj_im,neg_neg] at h ⊢
    linarith only [h,hWidth]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.inward_axis_depth_from_tip
#print axioms Nuttall.DeficitI.actual_stopped_lens_seam_depth_of_inward_tip
