import Nuttall.DeficitICauchyGraphStripFlux

/-! The exact curvilinear rectangle statement for a vertical graph strip.
The boundary is oriented bottom/right/top/left. The horizontal edges
remain in their affine [0,1] parameter. Thus artificial horizontal edges
shared by strips cancel directly when their endpoints agree. -/

open Complex MeasureTheory Set
open scoped Interval

namespace Nuttall.DeficitI

/-- Two C² parametrized graph sides suffice for Cauchy--Goursat. The
holomorphic integrand is continuous on its closed face, not across the
physical jump on the other side. -/
theorem cauchyGraphStrip_boundary_eq_zero
    (f : ℂ → ℂ) (L R l r l₂ r₂ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hL : ContinuousOn L (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hDL : ∀ y ∈ Ioo a b, HasDerivAt L (l y) y)
    (hDR : ∀ y ∈ Ioo a b, HasDerivAt R (r y) y)
    (hDl : ∀ y ∈ Ioo a b, HasDerivAt l (l₂ y) y)
    (hDr : ∀ y ∈ Ioo a b, HasDerivAt r (r₂ y) y)
    (hF : ContinuousOn f (Set.ofPred (fun z : ℂ => z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im))))
    (hDf : ∀ z : ℂ, z.im ∈ Ioo a b → z.re ∈ Ioo (L z.im) (R z.im) →
      DifferentiableAt ℂ f z)
    (hwidth : ∀ y ∈ Icc a b, L y < R y) :
    let Z : ℝ → ℝ → ℂ := fun t y => (L y : ℂ) + (t : ℂ) * (R y - L y) + (y : ℂ) * I
    ((∫ t in (0 : ℝ)..1, ((R a - L a : ℝ) : ℂ) * f (Z t a)) -
      (∫ t in (0 : ℝ)..1, ((R b - L b : ℝ) : ℂ) * f (Z t b))) +
      (∫ y in a..b, ((r y : ℂ) + I) * f (Z 1 y)) -
      (∫ y in a..b, ((l y : ℂ) + I) * f (Z 0 y)) = 0 := by
  let X : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Y : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let W (y : ℝ) : ℂ := (R y : ℂ) - (L y : ℂ)
  let w (y : ℝ) : ℂ := (r y : ℂ) - (l y : ℂ)
  let w₂ (y : ℝ) : ℂ := (r₂ y : ℂ) - (l₂ y : ℂ)
  let Z (x : ℝ × ℝ) : ℂ := (L x.2 : ℂ) + (x.1 : ℂ) * W x.2 + (x.2 : ℂ) * I
  let U (x : ℝ × ℝ) : ℂ := W x.2
  let V (x : ℝ × ℝ) : ℂ := (l x.2 : ℂ) + (x.1 : ℂ) * w x.2 + I
  let dZ (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ := U x • X + V x • Y
  let dU (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ := w x.2 • Y
  let dV (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
    w x.2 • X + ((l₂ x.2 : ℂ) + (x.1 : ℂ) * w₂ x.2) • Y
  have hYcc : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ h => h.2
  have hL0 := (Complex.continuous_ofReal.comp_continuousOn (hL.comp continuous_snd.continuousOn hYcc))
  have hR0 := (Complex.continuous_ofReal.comp_continuousOn (hR.comp continuous_snd.continuousOn hYcc))
  have hl0 := (Complex.continuous_ofReal.comp_continuousOn (hl.comp continuous_snd.continuousOn hYcc))
  have hr0 := (Complex.continuous_ofReal.comp_continuousOn (hr.comp continuous_snd.continuousOn hYcc))
  have Xc : Continuous (fun x : ℝ × ℝ => (x.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have Yc : Continuous (fun x : ℝ × ℝ => (x.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
  have Zc : ContinuousOn Z (Icc 0 1 ×ˢ Icc a b) :=
    (hL0.add (Xc.continuousOn.mul (hR0.sub hL0))).add (Yc.continuousOn.mul continuousOn_const)
  have hcU : ContinuousOn U (Icc 0 1 ×ˢ Icc a b) := hR0.sub hL0
  have hcV : ContinuousOn V (Icc 0 1 ×ˢ Icc a b) :=
    (hl0.add (Xc.continuousOn.mul (hr0.sub hl0))).add continuousOn_const
  have zRe (x : ℝ × ℝ) : (Z x).re = L x.2 + x.1*(R x.2-L x.2) := by
    simp [Z, W, Complex.mul_re]
  have zIm (x : ℝ × ℝ) : (Z x).im = x.2 := by simp [Z, W, Complex.mul_im]
  have zmaps : MapsTo Z (Icc (0:ℝ) 1 ×ˢ Icc a b)
      (Set.ofPred (fun z : ℂ => z.im ∈ Icc a b ∧ z.re ∈ Icc (L z.im) (R z.im))) := by
    intro x hx
    have hw := sub_nonneg.mpr (hwidth x.2 hx.2).le
    simp only [mem_ofPred_eq, zIm, zRe]
    exact ⟨hx.2, by nlinarith [mul_nonneg hx.1.1 hw], by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.2) hw]⟩
  have zDiff (x : ℝ × ℝ) (hx : x ∈ Ioo (0:ℝ) 1 ×ˢ Ioo a b) :
      DifferentiableAt ℂ f (Z x) := by
    have hw := sub_pos.mpr (hwidth x.2 ⟨hx.2.1.le, hx.2.2.le⟩)
    apply hDf
    · simpa only [zIm] using hx.2
    · simp only [zIm, zRe]
      exact ⟨by nlinarith [mul_pos hx.1.1 hw], by nlinarith [mul_pos (sub_pos.mpr hx.1.2) hw]⟩
  have dx (x : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ => (x.1 : ℂ)) X x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_fst
  have dy (x : ℝ × ℝ) : HasFDerivAt (fun x : ℝ × ℝ => (x.2 : ℂ)) Y x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have dyComp (g g' : ℝ → ℝ) (x : ℝ × ℝ) (h : HasDerivAt g (g' x.2) x.2) :
      HasFDerivAt (fun x : ℝ × ℝ => (g x.2 : ℂ)) ((g' x.2 : ℂ) • Y) x := by
    have H := Complex.ofRealCLM.hasFDerivAt.comp x (h.hasFDerivAt.comp x hasFDerivAt_snd)
    convert H using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro z
    simp [Y, Complex.ofReal_mul, mul_comm, smul_eq_mul]
  have zwDeriv (x : ℝ × ℝ) (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :
      HasFDerivAt U (dU x) x := by
    have H := (dyComp R r x (hDR _ hx.2)).sub (dyComp L l x (hDL _ hx.2))
    simpa [U, W, dU, w, Pi.sub_def, ← sub_smul] using H
  have zw₂Deriv (x : ℝ × ℝ) (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :
      HasFDerivAt (fun x : ℝ × ℝ => w x.2) (w₂ x.2 • Y) x := by
    have H := (dyComp r r₂ x (hDr _ hx.2)).sub (dyComp l l₂ x (hDl _ hx.2))
    simpa [w, w₂, Pi.sub_def, ← sub_smul] using H
  have zDeriv (x : ℝ × ℝ) (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :
      HasFDerivAt Z (dZ x) x := by
    have H := ((dyComp L l x (hDL _ hx.2)).add ((dx x).mul (zwDeriv x hx))).add ((dy x).mul_const I)
    convert H using 1
    apply ContinuousLinearMap.ext
    intro t
    simp only [dZ, V, dU, add_apply, smul_apply, smul_eq_mul]
    ring
  have vDeriv (x : ℝ × ℝ) (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :
      HasFDerivAt V (dV x) x := by
    have H := ((dyComp l l₂ x (hDl _ hx.2)).add ((dx x).mul (zw₂Deriv x hx))).add_const I
    convert H using 1
    apply ContinuousLinearMap.ext
    intro t
    simp only [dV, add_apply, smul_apply, smul_eq_mul]
    ring
  have H := cauchyPullbackRect_boundary_eq_zero f Z U V dZ dU dV a b hab (hF.comp Zc zmaps)
    hcU hcV zDiff zDeriv zwDeriv vDeriv
    (fun x => by simp [dZ, X, Y, smul_eq_mul])
    (fun x => by simp [dZ, X, Y, smul_eq_mul])
    (fun x => by simp [dU, dV, X, Y, smul_eq_mul])
  simpa [Z, U, V, W, w, Complex.ofReal_sub] using H

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchyGraphStrip_boundary_eq_zero
