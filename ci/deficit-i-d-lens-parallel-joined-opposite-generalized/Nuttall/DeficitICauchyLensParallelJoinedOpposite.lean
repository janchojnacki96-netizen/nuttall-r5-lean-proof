import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitILensGlobalBlend

/-! A true physical parallel lens arc and the opposite guarded joined
graph need only their existing common-height anchor. No continuation
through the joint or extra overlap below the anchor is required. -/

namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- The two actual horizontal model stops selected by C44 have
separation in the true plane, even if that interface gives only the
strict signs of the physical bank offsets. -/
theorem PhysicalEndpointInverseCertificate.parallel_anchor_opposite_gap
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K m e f : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hdhi : 0 < dhi) (hm : 0 ≤ m) (he : e ∈ Icc m S) (hf : f ∈ Icc m S)
    (hme : m < e) (hmf : m < f) (j : Bool) :
    (2*m)/((10/9 : ℝ)*dhi) ≤
      ‖D.Z (lensHorizontal m (!j) f) - D.Z (lensHorizontal m j e)‖ := by
  let p := lensHorizontal m j e
  let q := lensHorizontal m (!j) f
  have hpN : ‖p‖ = e := by
    dsimp only [p]
    rw [← lensBeta_polar_eq_horizontal m e j hm hme]
    exact lensPoint_norm e j _ (hm.trans he.1)
  have hqN : ‖q‖ = f := by
    dsimp only [q]
    rw [← lensBeta_polar_eq_horizontal m f (!j) hm hmf]
    exact lensPoint_norm f (!j) _ (hm.trans hf.1)
  have hp : p ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using he.2
  have hq : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hqN] using hf.2
  have hg : 2*m ≤ ‖q-p‖ := by
    cases j
    · simpa only [p,q,Bool.not_false] using lensHorizontal_opposite_gap m f e hm
    · rw [norm_sub_rev]
      simpa only [p,q,Bool.not_true] using lensHorizontal_opposite_gap m e f hm
  exact (div_le_div_of_nonneg_right hg (by positivity)).trans (D.distortion p hp q hq).1

private theorem d8_signed_abs_eq {σ x : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hx : 0 ≤ (-σ)*x) : |x| = (-σ)*x := by
  rcases hs with h | h
  · rw [h,neg_one_mul] at hx ⊢
    exact abs_of_nonpos (neg_nonneg.mp hx)
  · rw [h,neg_neg,one_mul] at hx ⊢
    exact abs_of_nonneg hx

/-- An actual unit-speed parallel parametrization uses this estimate at
its model index. The opposite path is the actual guarded graph on its
inward side. The only graph slope input is its existing anchored
Lipschitz estimate on the supported interval. -/
theorem PhysicalEndpointInverseCertificate.parallel_physicalGraphOpposite_distance
    {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {R S dlo dhi K ρ e f r y M : ℝ}
    (g : ℝ → ℝ)
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (q : Scales) (tipUpper bank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hS : q.S = S) (hρ : 0 < ρ) (hC₁ : 0 < q.C₁)
    (hsmall : 2*q.c₁ ≤ q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hr : r ∈ Icc (2*(q.C₁*ρ)) e) (he : e < S)
    (hf : f ∈ Icc (2*(q.C₁*ρ)) S) (hM : 0 ≤ M) :
    let j := endpointLensUpper tipUpper bank
    let m := q.c₁*ρ
    let p₀ := D.Z (lensHorizontal m j e)
    graphPoint g p₀.im = D.Z (lensHorizontal m (!j) f) →
    0 ≤ (-sideSign tipUpper)*(y-p₀.im) →
    |g y - g p₀.im| ≤ M*|y-p₀.im| →
    ((2*m)/((10/9 : ℝ)*dhi))/(1+d8LensTurnSpeedCap dlo/q.my+M) ≤
      ‖graphPoint g y - D.Z (lensTransition ρ q.c₁ q.C₁ j r)‖ := by
  intro j m p₀ hjoin hy hLip
  let z := D.Z (lensHorizontal m j r)
  let v := graphPoint g y - z
  let V := d8LensTurnSpeedCap dlo
  have hV : 0 < V := by dsimp only [V,d8LensTurnSpeedCap]; positivity
  have hm : 0 ≤ m := mul_nonneg q.c₁_pos.le hρ.le
  have hlow : m < 2*(q.C₁*ρ) := by
    have H := mul_le_mul_of_nonneg_right hsmall hρ.le
    have H' : 0 < m := mul_pos q.c₁_pos hρ
    change q.c₁*ρ < _
    change 0 < q.c₁*ρ at H'
    nlinarith only [H,H']
  have hhor (t : ℝ) (ht : 2*(q.C₁*ρ) ≤ t) :
      lensTransition ρ q.c₁ q.C₁ j t = lensHorizontal m j t :=
    (d8LensTurn_parallel_modelJet_of_ge j hρ q.c₁_pos hC₁ hsmall ht).1
  have hincr : q.my*(e-r) ≤ (-sideSign tipUpper)*(p₀.im-z.im) := by
    have he' : e ∈ Icc (2*(q.C₁*ρ)) e := ⟨hr.1.trans hr.2,le_rfl⟩
    exact d8PhysicalParallelLens_signedHeight_increment C j hm hlow
      (hS.symm ▸ he.le) hr he' hr.2
  have hRn : 0 ≤ (-sideSign tipUpper)*(p₀.im-z.im) :=
    (mul_nonneg q.my_pos.le (sub_nonneg.mpr hr.2)).trans hincr
  have hYn : 0 ≤ (-sideSign tipUpper)*(y-z.im) := by linarith only [hRn,hy]
  have hIm : |y-z.im| ≤ ‖v‖ := by
    simpa [v,graphPoint,Complex.sub_im,Complex.mul_im] using Complex.abs_im_le_norm v
  have hY : |y-p₀.im| ≤ ‖v‖ := calc
    _ = (-sideSign tipUpper)*(y-p₀.im) := d8_signed_abs_eq C.sign hy
    _ ≤ (-sideSign tipUpper)*(y-z.im) := by linarith only [hRn]
    _ = |y-z.im| := (d8_signed_abs_eq C.sign hYn).symm
    _ ≤ _ := hIm
  have hdist : q.my*(e-r) ≤ ‖v‖ := calc
    _ ≤ (-sideSign tipUpper)*(p₀.im-z.im) := hincr
    _ ≤ (-sideSign tipUpper)*(y-z.im) := by linarith only [hy]
    _ = |y-z.im| := (d8_signed_abs_eq C.sign hYn).symm
    _ ≤ _ := hIm
  have hchord : ‖p₀-z‖ ≤ V*(e-r) := by
    have he' : e ∈ Icc (2*(q.C₁*ρ)) e := ⟨hr.1.trans hr.2,le_rfl⟩
    have H := D.regular_lensParallel j hρ q.c₁_pos hC₁ hsmall hdlo hdhi he'.1 he
    have hNorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (H.curve_deriv t (H.compact_subset ht)).hasDerivWithinAt)
      H.speed_upper (convex_Icc _ _) hr he'
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2),
      hhor e he'.1,hhor r hr.1] at hNorm
    exact hNorm
  have hPr : |z.re-p₀.re| ≤ (V/q.my)*‖v‖ := calc
    _ = |p₀.re-z.re| := abs_sub_comm _ _
    _ ≤ ‖p₀-z‖ := by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (p₀-z)
    _ ≤ V*(e-r) := hchord
    _ ≤ V*(‖v‖/q.my) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ q.my_pos).2 (by simpa only [mul_comm] using hdist)) hV.le
    _ = _ := by simp only [div_eq_mul_inv]; ring
  have hGr : |g p₀.im - g y| ≤ M*‖v‖ := by
    rw [abs_sub_comm]
    exact hLip.trans (mul_le_mul_of_nonneg_left hY hM)
  have hRe : |g y-z.re| ≤ ‖v‖ := by
    simpa [v,graphPoint,Complex.sub_re,Complex.mul_re] using Complex.abs_re_le_norm v
  have hA : (2*m)/((10/9 : ℝ)*dhi) ≤ ‖graphPoint g p₀.im-p₀‖ := by
    rw [hjoin]
    exact D.parallel_anchor_opposite_gap hdhi hm
      ⟨hlow.le.trans (hr.1.trans hr.2),he.le⟩ ⟨hlow.le.trans hf.1,hf.2⟩
      (hlow.trans_le (hr.1.trans hr.2)) (hlow.trans_le hf.1) j
  have hARe : ‖graphPoint g p₀.im-p₀‖ = |g p₀.im-p₀.re| := by
    have h : graphPoint g p₀.im-p₀ = ((g p₀.im-p₀.re : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [graphPoint,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    rw [h,Complex.norm_real,Real.norm_eq_abs]
  have htotal : (2*m)/((10/9 : ℝ)*dhi) ≤ (1+V/q.my+M)*‖v‖ := calc
    _ ≤ |g p₀.im-p₀.re| := hA.trans_eq hARe
    _ ≤ |g p₀.im-g y|+(|g y-z.re|+|z.re-p₀.re|) := by
      rw [show g p₀.im-p₀.re = (g p₀.im-g y)+((g y-z.re)+(z.re-p₀.re)) by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ M*‖v‖+(‖v‖+(V/q.my)*‖v‖) := add_le_add hGr (add_le_add hRe hPr)
    _ = _ := by ring
  have hD : 0 < 1+V/q.my+M := by positivity [q.my_pos]
  rw [hhor r hr.1]
  exact (div_le_iff₀ hD).2 (by simpa only [mul_comm] using htotal)

theorem PhysicalEndpointInverseCertificate.parallel_joinedOpposite_distance
    {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {R S dlo dhi K ρ e f r y M l u a w : ℝ}
    {χ x : ℝ → ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (q : Scales) (tipUpper bank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hS : q.S = S) (hρ : 0 < ρ) (hC₁ : 0 < q.C₁)
    (hsmall : 2*q.c₁ ≤ q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hr : r ∈ Icc (2*(q.C₁*ρ)) e) (he : e < S)
    (hf : f ∈ Icc (2*(q.C₁*ρ)) S) (hM : 0 ≤ M) :
    let j := endpointLensUpper tipUpper bank
    let m := q.c₁*ρ
    let p₀ := D.Z (lensHorizontal m j e)
    let g := joinedPhysical l u a w ρ (!bank) χ x
    graphPoint g p₀.im = D.Z (lensHorizontal m (!j) f) →
    0 ≤ (-sideSign tipUpper)*(y-p₀.im) →
    |g y - g p₀.im| ≤ M*|y-p₀.im| →
    ((2*m)/((10/9 : ℝ)*dhi))/(1+d8LensTurnSpeedCap dlo/q.my+M) ≤
      ‖graphPoint g y - D.Z (lensTransition ρ q.c₁ q.C₁ j r)‖ := by
  intro j m p₀ g hjoin hy hLip
  exact parallel_physicalGraphOpposite_distance g D q tipUpper bank C hS hρ hC₁
    hsmall hdlo hdhi hr he hf hM hjoin hy hLip

end
end Nuttall.DeficitI
