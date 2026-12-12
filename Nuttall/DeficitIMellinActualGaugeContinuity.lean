import Nuttall.DeficitIMellinActualExteriorTails

/-! Continuity of the literal exponential gauge on either
regular physical vertical tail. No new branch of logarithm is
selected. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.RightStripBoundary
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- On an actual regular vertical tail the chosen sheet v has
nonzero imaginary part. In particular v and 1-v both lie in the
principal slit plane at the target, so the literal gauge is
continuous across the vertical source ray. -/
theorem physicalMellinOuterExponential_continuousAt_vertical
    {a b u h R lam ε q y : ℝ} {χ : ℝ→ℝ}
    (hb : 0<b) (hu : 0<u) (hy : b < |y|)
    (hc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y ∈ Ioo (-b) b, a<χ y) (ell : ℂ) :
    ContinuousAt (physicalMellinOuterExponential a b u h R lam ε q χ ell) (cartPoint a y) := by
  let w := cartPoint a y
  let T := curvedRoot a b χ w
  let v (z : ℂ) := ((a:ℂ)-z+curvedRoot a b χ z)/(2*(u:ℂ))
  have hy₀ : y≠0 := by
    intro H
    rw [H,abs_zero] at hy
    exact (not_lt_of_ge hb.le) hy
  have hOff : w∉curvedCut b χ := by
    intro H
    have hHeight : w.im∈Icc (-b) b := H.1
    rw [show w.im=y by simp [w,cartPoint_im]] at hHeight
    exact (not_le_of_gt hy) (abs_le.mpr hHeight)
  have hA : w≠cartPoint a b := by
    intro H
    have he := congrArg Complex.im H
    simp only [w,cartPoint_im] at he
    rw [he,abs_of_pos hb] at hy
    exact (lt_irrefl b) hy
  have hB : w≠cartPoint a (-b) := by
    intro H
    have he := congrArg Complex.im H
    simp only [w,cartPoint_im] at he
    rw [he,abs_neg,abs_of_pos hb] at hy
    exact (lt_irrefl b) hy
  have hSq : T^2=(w-cartPoint a b)*(w-cartPoint a (-b)) :=
    curvedRoot_square (χ:=χ) hA hB
  have hVIm : (v w).im≠0 := by
    intro hv
    have hVC : ((2*u:ℝ):ℂ)*v w = (a:ℂ)-w+T := by
      dsimp only [v,T]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    have hV := congrArg Complex.im hVC
    have him : T.im=y := by
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
        Complex.sub_im,w,cartPoint_im,hv,mul_zero,zero_mul,zero_add,sub_zero] at hV
      linarith only [hV]
    have hSI := congrArg Complex.im hSq
    simp only [pow_two,Complex.mul_im,Complex.sub_re,Complex.sub_im,w,cartPoint_re,
      cartPoint_im,sub_self,zero_mul,mul_zero,zero_add,add_zero,him] at hSI
    have hp : T.re*y=0 := by nlinarith only [hSI]
    have hre : T.re=0 := (mul_eq_zero.mp hp).resolve_right hy₀
    have hSR := congrArg Complex.re hSq
    simp only [pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,w,cartPoint_re,
      cartPoint_im,sub_self,zero_mul,mul_zero,him,hre] at hSR
    nlinarith only [hSR,mul_pos hb hb]
  have hVSlit : v w∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hVIm)
  have hOneIm : (1-v w).im≠0 := by
    simp only [Complex.sub_im,Complex.one_im,zero_sub,neg_ne_zero]
    exact hVIm
  have hOneSlit : 1-v w∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hOneIm)
  have hTc : ContinuousAt (curvedRoot a b χ) w :=
    ((curvedRoot_holomorphic hb hc hL hR hχ) w hOff).continuousAt
  have hv : ContinuousAt v w :=
    ((continuousAt_const.sub continuousAt_id).add hTc).div_const _
  have hLogV : ContinuousAt (fun z => Complex.log (v z)) w :=
    (Complex.differentiableAt_log hVSlit).continuousAt.comp hv
  have hOne : Tendsto (fun z : ℂ => 1-v z) (𝓝 w) (𝓝 (1-v w)) :=
    (tendsto_const_nhds (x:=(1:ℂ))).sub hv.tendsto
  have hLogAtOne : Tendsto Complex.log (𝓝 (1-v w)) (𝓝 (Complex.log (1-v w))) :=
    (Complex.differentiableAt_log hOneSlit).continuousAt.tendsto
  have hLogOne : ContinuousAt (fun z => Complex.log (1-v z)) w :=
    hLogAtOne.comp hOne
  have hScale : ContinuousAt (fun z : ℂ => (2:ℂ)-(ε:ℂ)*z) w :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have hG : ContinuousAt (fun z => localG u h R lam ε z (v z)) w := by
    unfold localG
    exact ((((continuousAt_const.mul hv).add (hScale.mul hLogOne)).sub
      (continuousAt_const.mul hLogV)).add continuousAt_const).sub continuousAt_const
  change ContinuousAt (fun z => Complex.exp ((q:ℂ)*(localG u h R lam ε z (v z)-ell/2))) w
  exact Complex.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (hG.sub continuousAt_const))

/-- Both actual rays, with one common geometry and unchanged
vertical height; either normal bank can use this same value. -/
theorem physicalMellinOuterExponential_continuousAt_tail
    {a b u h R lam ε q σ s : ℝ} {χ : ℝ→ℝ}
    (DP : PhaseData a b u h R lam ε) (hσ : σ=1 ∨ σ= -1) (hs : 0<s)
    (hc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y ∈ Ioo (-b) b, a<χ y) (ell : ℂ) :
    ContinuousAt (physicalMellinOuterExponential a b u h R lam ε q χ ell)
      (physicalMellinTailPoint a b σ 0 s) := by
  have hY : b < |σ*(b+s)| := by
    have H := physicalMellinTailPoint_abs_im (a:=a) (x:=0) DP.b_pos.le hs.le hσ
    simp only [physicalMellinTailPoint,cartPoint_im] at H
    rw [H]
    linarith only [hs]
  simpa only [physicalMellinTailPoint,add_zero] using
    (physicalMellinOuterExponential_continuousAt_vertical (q:=q) DP.b_pos DP.u_pos hY hc hL hR hχ ell)

end

#print axioms Nuttall.DeficitI.physicalMellinOuterExponential_continuousAt_vertical
#print axioms Nuttall.DeficitI.physicalMellinOuterExponential_continuousAt_tail

end Nuttall.DeficitI
