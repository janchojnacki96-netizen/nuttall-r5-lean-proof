import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! The physical normal to an upward opened lip reverses the
horizontal signed graph gap, with the actual ordinate allowed
to move. A slope-dependent term controls that displacement. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Literal D physical target. The signed amplitude is the
orientation times the bank, not a separately chosen graph sign. -/
def openedLipPhysicalNormal (p v : ℂ) (σ h : ℝ) : ℂ :=
  p+(((σ*h:ℝ):ℂ)*Complex.I)*v

theorem openedLipPhysicalNormal_re (p v : ℂ) (σ h : ℝ) :
    (openedLipPhysicalNormal p v σ h).re=p.re-(σ*h)*v.im := by
  simp [openedLipPhysicalNormal,Complex.mul_re,Complex.mul_im] <;> ring

theorem openedLipPhysicalNormal_im (p v : ℂ) (σ h : ℝ) :
    (openedLipPhysicalNormal p v σ h).im=p.im+(σ*h)*v.re := by
  simp [openedLipPhysicalNormal,Complex.mul_re,Complex.mul_im]

theorem openedLipPhysicalNormal_tendsto (p v : ℂ) (σ : ℝ) :
    Tendsto (openedLipPhysicalNormal p v σ) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have hC : Continuous (openedLipPhysicalNormal p v σ) := by
    unfold openedLipPhysicalNormal
    fun_prop
  have h0 : openedLipPhysicalNormal p v σ 0=p := by simp [openedLipPhysicalNormal]
  have H : Tendsto (openedLipPhysicalNormal p v σ) (𝓝[>] (0:ℝ))
      (𝓝 (openedLipPhysicalNormal p v σ 0)) :=
    (hC.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [h0] at H
  exact H

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary derivative of the *actual* signed side test at
a native regular point. In particular the normal motion of
the ordinate has not been frozen. -/
theorem openedLipPhysicalNormal_graphGap_hasDerivAt
    {X : ℝ→ℝ} {p v : ℂ} {xp : ℝ}
    (hX : HasDerivAt X xp p.im) (hTan : v.re=xp*v.im) (σ : ℝ) :
    HasDerivAt (fun t : ℝ => (openedLipPhysicalNormal p v σ t).re-
      X (openedLipPhysicalNormal p v σ t).im)
      (-σ*(v.im*(1+xp^2))) 0 := by
  let f (t : ℝ) := p.re-(σ*v.im)*t
  let g (t : ℝ) := p.im+(σ*v.re)*t
  have hf : HasDerivAt f (-(σ*v.im)) 0 := by
    have H := (hasDerivAt_const_mul (x:=(0:ℝ)) (-(σ*v.im))).const_add p.re
    change HasDerivAt (fun t : ℝ => p.re+ (-(σ*v.im))*t) (-(σ*v.im)) 0 at H
    convert H using 1 <;> simp [f,neg_mul,sub_eq_add_neg]
  have hg : HasDerivAt g (σ*v.re) 0 := by
    have H := (hasDerivAt_const_mul (x:=(0:ℝ)) (σ*v.re)).const_add p.im
    change HasDerivAt (fun t : ℝ => p.im+(σ*v.re)*t) (σ*v.re) 0 at H
    exact H
  have hX' : HasDerivAt X xp (g 0) := by simpa [g] using hX
  have H : HasDerivAt (fun t => f t-X (g t)) (-(σ*v.im)-xp*(σ*v.re)) 0 :=
    hf.sub (hX'.comp 0 hg)
  have heq : (fun t : ℝ => f t-X (g t))=
      (fun t : ℝ => (openedLipPhysicalNormal p v σ t).re-X (openedLipPhysicalNormal p v σ t).im) := by
    funext t
    rw [openedLipPhysicalNormal_re,openedLipPhysicalNormal_im]
    unfold f g
    rw [show (σ*v.im)*t=(σ*t)*v.im by ring,show (σ*v.re)*t=(σ*t)*v.re by ring]
  have hval : -(σ*v.im)-xp*(σ*v.re)= -σ*(v.im*(1+xp^2)) := by rw [hTan]; ring
  rwa [heq,hval] at H

/-- For the actual positive native height direction the + normal
enters the west side of the lip and the − normal enters the
east side. Valid on a one-sided ordinary normal path only. -/
theorem openedLipPhysicalNormal_graphSides
    {X : ℝ→ℝ} {p v : ℂ} {xp : ℝ}
    (hAt : p.re=X p.im) (hX : HasDerivAt X xp p.im)
    (hTan : v.re=xp*v.im) (hUp : 0<v.im) :
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      (openedLipPhysicalNormal p v 1 t).re<X (openedLipPhysicalNormal p v 1 t).im) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ),
      X (openedLipPhysicalNormal p v (-1) t).im<(openedLipPhysicalNormal p v (-1) t).re) := by
  let gap (σ t : ℝ) := (openedLipPhysicalNormal p v σ t).re-X (openedLipPhysicalNormal p v σ t).im
  have hZero (σ : ℝ) : gap σ 0=0 := by simp [gap,openedLipPhysicalNormal,hAt]
  have hV : 0<v.im*(1+xp^2) := mul_pos hUp (by positivity)
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hDer (σ : ℝ) : HasDerivAt (gap σ) (-σ*(v.im*(1+xp^2))) 0 :=
    openedLipPhysicalNormal_graphGap_hasDerivAt hX hTan σ
  constructor
  · have hN : -(1:ℝ)*(v.im*(1+xp^2))<0 := by linarith only [hV]
    have HH := (hDer 1).tendsto_slope_zero_right.eventually (Iio_mem_nhds hN)
    filter_upwards [hPos,HH] with t ht hs
    change t⁻¹ • (gap 1 (0+t)-gap 1 0)<0 at hs
    rw [zero_add,hZero,sub_zero,smul_eq_mul] at hs
    have H := mul_lt_mul_of_pos_left hs ht
    rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at H
    exact sub_neg.mp H
  · have hP : 0< -(-1:ℝ)*(v.im*(1+xp^2)) := by linarith only [hV]
    have HH := (hDer (-1)).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hP)
    filter_upwards [hPos,HH] with t ht hs
    change 0<t⁻¹ • (gap (-1) (0+t)-gap (-1) 0) at hs
    rw [zero_add,hZero,sub_zero,smul_eq_mul] at hs
    have H := mul_lt_mul_of_pos_left hs ht
    rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_zero] at H
    exact sub_pos.mp H

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.openedLipPhysicalNormal_graphGap_hasDerivAt
#print axioms Nuttall.DeficitI.openedLipPhysicalNormal_graphSides
