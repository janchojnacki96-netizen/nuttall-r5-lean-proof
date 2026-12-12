import Nuttall.DeficitILensCommonCollar

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Set Metric
noncomputable section

private theorem horizontalDeriv
    {f : ℂ → ℂ} {v g : ℂ} {d : ℝ}
    (h : HasDerivAt f g (v + (d : ℂ))) :
    HasDerivAt (fun t : ℝ => f (v + (t : ℂ))) g d := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 d := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' d).ofReal_comp
  have H := h.comp d (hc.const_add v)
  simpa only [Function.comp_def, mul_one] using H

/-- Signed height order on the whole certified model horizontal line,
including the portion beyond a chosen native stop. The inverse
vertical derivative bound is valid on the whole model disk, not only
the clipped native parallel. -/
theorem Chart.model_horizontal_signed_height_lt
    {q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {p v : ℂ} (hp : p ∈ closedBall (0 : ℂ) q.S)
    (hv : v ∈ closedBall (0 : ℂ) q.S) (him : p.im = v.im)
    (hre : p.re < v.re) :
    σ * (Z p).im < σ * (Z v).im := by
  let w := (p.im : ℂ) * Complex.I
  let B : Set ℝ := (fun x : ℝ => w + (x : ℂ)) ⁻¹' closedBall (0 : ℂ) q.S
  have Bconv : Convex ℝ B :=
    ((convex_closedBall (0 : ℂ) q.S).translate_preimage_right w).linear_preimage
      Complex.ofRealCLM.toLinearMap
  have hp0 : w + (p.re : ℂ) = p := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
  have hv0 : w + (v.re : ℂ) = v := by
    apply Complex.ext <;> simp [w, him, Complex.mul_re, Complex.mul_im]
  have hpB : p.re ∈ B := by show w + (p.re : ℂ) ∈ closedBall (0 : ℂ) q.S; rwa [hp0]
  have hvB : v.re ∈ B := by show w + (v.re : ℂ) ∈ closedBall (0 : ℂ) q.S; rwa [hv0]
  let g : ℝ → ℝ := fun x => σ * (Z (w + (x : ℂ))).im
  have hg (x : ℝ) (hx : x ∈ B) :
      HasDerivAt g (σ * (ZPrime (w + (x : ℂ))).im) x := by
    have H := horizontalDeriv (D.inverse _ hx).1
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x H
    simpa only [g, Function.comp_def, Complex.imCLM_apply] using H'.const_mul σ
  have hmono : StrictMonoOn g B := strictMonoOn_of_deriv_pos Bconv
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      have hx' : x ∈ B := interior_subset hx
      rw [(hg x hx').deriv]
      exact q.my_pos.trans_le (D.vertical (show w + (x : ℂ) ∈ closedBall (0 : ℂ) q.S from hx')))
  simpa only [g,hp0,hv0] using hmono hpB hvB hre

/-- On the same vertical model offset, any point lying to the left of
the native stop has already passed its physical endpoint height. This
is the exclusion needed when the exact raw classifier is used only
on the tip side of that stop. -/
theorem Chart.model_horizontal_after_stop_not_on_tip_side
    {q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {p stop : ℂ} (hp : p ∈ closedBall (0 : ℂ) q.S)
    (hs : stop ∈ closedBall (0 : ℂ) q.S) (hIm : p.im = stop.im)
    (hSide : σ * (Z stop).im ≤ σ * (Z p).im) :
    stop.re ≤ p.re :=
  le_of_not_gt (fun hr => (not_lt_of_ge hSide) (D.model_horizontal_signed_height_lt hp hs hIm hr))

end
end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.model_horizontal_signed_height_lt
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.model_horizontal_after_stop_not_on_tip_side
