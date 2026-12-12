import Nuttall.DeficitIPhysicalTipCurvedRootLift

/-! Explicit anchor on the physical upward vertical ray, with the sign
checked from the published quarter-root formula. This point is off K;
a sector may use it through a proved continuous boundary extension. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
noncomputable section

theorem physicalTip_curvedRoot_upper_vertical_anchor
    {a b t : ℝ} {χ : ℝ → ℝ} (hb : 0 < b) (ht : 0 < t) :
    let w := cartPoint a (b+t)
    let x := t/(2*b+t)
    curvedRoot a b χ w = I*(((2*b+t)*(Real.exp (Real.log x/4))^2:ℝ):ℂ) ∧
      0 < (curvedRoot a b χ w).im := by
  intro w x
  have hd0 : 0 < 2*b+t := by linarith
  have hd : ((2*b+t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  have hx : 0 < x := div_pos ht hd0
  have hNum : w-cartPoint a b = I*(t:ℂ) := by
    unfold w cartPoint
    push_cast
    ring
  have hDen : w-cartPoint a (-b) = I*((2*b+t:ℝ):ℂ) := by
    unfold w cartPoint
    push_cast
    ring
  have hRatio : cutRatio a b w = (x:ℂ) := by
    rw [cutRatio,hNum,hDen]
    dsimp [x]
    rw [Complex.ofReal_div]
    field_simp [Complex.I_ne_zero,hd] <;> ring
  have hIm : b < w.im := by simp [w,ht]
  have hJ : w ∉ oldSlit a b := fun h => (not_lt_of_ge hIm.le) h.2.2
  have hU : w ∉ betweenCuts a b χ := fun h => (not_lt_of_ge hIm.le) h.1.2
  have hGamma : curvedGamma a b χ w = (Real.exp (Real.log x/4):ℂ) := by
    have hlog4 : Complex.log (x:ℂ)/4 = ((Real.log x/4:ℝ):ℂ) := by
      calc
        _ = (Real.log x:ℂ)/4 :=
          congrArg (fun z : ℂ => z/4) (Complex.ofReal_log hx.le).symm
        _ = _ := by rw [Complex.ofReal_div] <;> norm_num
    rw [gamma_outside_cuts hb hJ hU,hRatio,principalQuarter,hlog4,← Complex.ofReal_exp]
  have hRoot : curvedRoot a b χ w = I*(((2*b+t)*(Real.exp (Real.log x/4))^2:ℝ):ℂ) := by
    rw [curvedRoot,hDen,hGamma]
    push_cast
    ring
  refine ⟨hRoot,?_⟩
  rw [hRoot]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,one_mul,zero_add]
  positivity

/-- A chart lift at this anchor has the physical sign if it is the
first-quadrant square root of i*t. Only nonnegative real and imaginary
parts are needed, since its square already implies it is nonzero. -/
theorem physicalTip_upper_vertical_anchor_chart_root
    {a b u t : ℝ} {χ : ℝ → ℝ} {v : ℂ} (hb : 0 < b) (hu : 0 < u) (ht : 0 < t)
    (hRe : 0 ≤ v.re) (hIm : 0 ≤ v.im)
    (hv : v^2 = cartPoint a (b+t)-endpointPoint a b 1) :
    let A := endpointPoint a b 1
    let w := cartPoint a (b+t)
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b 1
    v * rootFactor c B₀ (w-A) = curvedRoot a b χ w := by
  intro A w c B₀
  let F := rootFactor c B₀ (w-A)
  let T := curvedRoot a b χ w
  have hP : w ≠ cartPoint a b := by
    intro he
    have H := congrArg Complex.im he
    simp only [w,cartPoint_im] at H
    linarith
  have hM : w ≠ cartPoint a (-b) := by
    intro he
    have H := congrArg Complex.im he
    simp only [w,cartPoint_im] at H
    linarith
  have hξ : w-A = I*(t:ℂ) := by
    have he : A = cartPoint a b := by apply Complex.ext <;> simp [A,endpointPoint]
    rw [he]
    unfold w cartPoint
    push_cast
    ring
  have hc : c = I*((2*b:ℝ):ℂ) := by
    apply Complex.ext <;>
      simp [c,A,endpointPoint,Complex.mul_re,Complex.mul_im] <;> ring
  let x := 1+t/(2*b)
  have hd : ((2*b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hx : 0 < x := by dsimp [x]; positivity
  have hry : 1+(w-A)/c = (x:ℂ) := by
    rw [hξ,hc]
    dsimp [x]
    rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div]
    field_simp [Complex.I_ne_zero,hd] <;> ring
  let m := Real.exp (Real.log x/2)
  have hFac : F = B₀*(m:ℂ) := by
    unfold F rootFactor m
    have hlog2 : Complex.log (x:ℂ)/2 = ((Real.log x/2:ℝ):ℂ) := by
      rw [Complex.ofReal_div,Complex.ofReal_log hx.le] <;> norm_num
    rw [hry,hlog2,← Complex.ofReal_exp]
  have hF₁ : F.re = Real.sqrt b*m := by
    rw [hFac,Complex.mul_re]
    simp [B₀,endpointFactor]
  have hF₂ : F.im = Real.sqrt b*m := by
    rw [hFac,Complex.mul_im]
    simp [B₀,endpointFactor]
  have hsum : 0 < v.re+v.im := by
    by_contra! hn
    have hre : v.re = 0 := by linarith
    have him : v.im = 0 := by linarith
    have hV0 : v=0 := Complex.ext (by simpa using hre) (by simpa using him)
    rw [hV0,zero_pow (by norm_num),hξ] at hv
    exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')) hv.symm
  have hImChart : 0 < (v*F).im := by
    rw [Complex.mul_im,hF₂,hF₁]
    have hp : 0 < (v.re+v.im)*(Real.sqrt b*m) := mul_pos hsum (by dsimp [m]; positivity)
    linarith only [show v.re*(Real.sqrt b*m)+v.im*(Real.sqrt b*m) =
      (v.re+v.im)*(Real.sqrt b*m) by ring,hp]
  have H := physicalTip_curvedRoot_lift_exact (u := u) (h := 0) (R := 0)
    (lam := 0) (ε := 0) (χ := χ) hb hu true hP hM
  have hvT : (T/F)^2 = w-A := H.2.1
  have hTF : T/F*F = T := H.2.2.1
  have hSq : (v*F)^2 = T^2 := by
    calc
      _ = (w-A)*F^2 := by rw [mul_pow,hv]
      _ = ((T/F)*F)^2 := by rw [mul_pow,hvT]
      _ = _ := by rw [hTF]
  have hEither : v*F = T ∨ v*F = -T := by
    have hh : (v*F-T)*(v*F+T)=0 := by linear_combination hSq
    exact (mul_eq_zero.mp hh).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hEither with he | he
  · exact he
  have hTp : 0 < T.im := (physicalTip_curvedRoot_upper_vertical_anchor (χ := χ) hb ht).2
  rw [he,Complex.neg_im] at hImChart
  linarith

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTip_curvedRoot_upper_vertical_anchor
#print axioms Nuttall.DeficitI.physicalTip_upper_vertical_anchor_chart_root
