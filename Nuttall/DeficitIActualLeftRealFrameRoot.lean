import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILowerEndpointGraph

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot CurvedQuarterRoot PhysicalPhaseAdapter
open LowerEndpointGraph
noncomputable section

/-- On the real outer left frame, the actual curved-root sheet,
not a newly chosen square root, is negative. The argument uses the
same principal-quarter value of Γ that defines curvedRoot off both
cuts; the sign is recovered from Re(Γ²)>0. -/
theorem actual_curvedRoot_real_left_frame_sign
    {a b x : ℝ} {χ : ℝ→ℝ} (hb : 0<b) (hx : x<a) :
    let T := curvedRoot a b χ (x:ℂ)
    T.im=0 ∧ T.re<0 ∧ T.re^2=(x-a)^2+b^2 := by
  intro T
  let w := (x:ℂ)
  have hW : w.re<a := by simpa only [w,Complex.ofReal_re] using hx
  have hY : -b<w.im := by simp only [w,Complex.ofReal_im]; linarith
  have hA : w≠cartPoint a b := by
    intro e
    have H := congrArg Complex.re e
    rw [cartPoint_re] at H
    exact (ne_of_lt hW) H
  have hB : w≠cartPoint a (-b) := by
    intro e
    have H := congrArg Complex.re e
    rw [cartPoint_re] at H
    exact (ne_of_lt hW) H
  have hSq : T^2=(w-(a:ℂ))^2+(b:ℂ)^2 := by
    rw [show T^2=(w-cartPoint a b)*(w-cartPoint a (-b)) from curvedRoot_square hA hB]
    unfold cartPoint
    simp only [Complex.ofReal_neg]
    linear_combination -((b:ℂ)^2)*Complex.I_sq
  have hSr := congrArg Complex.re hSq
  have hSi := congrArg Complex.im hSq
  simp only [w,pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,
    zero_mul,zero_add,add_zero] at hSr hSi
  have hTi : T.im=0 := by
    by_contra hne
    have hP : T.re*T.im=0 := by linarith only [hSi]
    have hZ : T.re=0 := (mul_eq_zero.mp hP).resolve_right hne
    rw [hZ,zero_mul] at hSr
    nlinarith only [hSr,sq_nonneg T.im,sq_nonneg (x-a),sq_pos_of_pos hb]
  have hT2 : T.re^2=(x-a)^2+b^2 := by simpa only [hTi,mul_zero,sub_zero,pow_two] using hSr
  let Q := curvedGamma a b χ w ^ 2
  have hQ : 0<Q.re := by
    have hJ : w∉oldSlit a b := fun h => (ne_of_lt hW) h.1
    have hU : w∉betweenCuts a b χ := fun h => (not_lt_of_ge hW.le) h.2.1
    let y := cutRatio a b w
    have hy := cutRatio_im_left (w:=w) hb hY hW
    have hu : y.arg<Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hy.ne')
    have hl := Complex.neg_pi_lt_arg y
    have hpow : Q = Complex.exp (Complex.log y / 2) := by
      unfold Q
      rw [gamma_outside_cuts hb hJ hU]
      change (Complex.exp (Complex.log y/4))^2 = _
      rw [pow_two,← Complex.exp_add]
      congr 1 <;> ring
    rw [hpow, Complex.exp_re,show (Complex.log y/2).im=y.arg/2 by
      rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.log_im]]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)
  have hD : T = (w-cartPoint a (-b))*Q := rfl
  have hDR := congrArg Complex.re hD
  have hDI := congrArg Complex.im hD
  simp only [w,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,cartPoint_re,cartPoint_im,zero_sub,neg_neg,hTi] at hDR hDI
  have hRel : T.re*(x-a)=((x-a)^2+b^2)*Q.re := by
    linear_combination (x-a)*hDR+b*hDI
  have hPos : 0<T.re*(x-a) := by
    rw [hRel]
    exact mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb)) hQ
  have hTneg : T.re<0 := by
    by_contra! H
    exact (not_le_of_gt hPos) (mul_nonpos_of_nonneg_of_nonpos H (sub_nonpos.mpr hx.le))
  exact ⟨hTi,hTneg,hT2⟩

/-- Exact selected gauge guards on the entire real left framing
range, including zero when a>0. Thus exp(qG) genuinely glues
across this artificial horizontal cut. -/
theorem actual_left_real_frame_rootSheet_guards
    {a b u x : ℝ} {χ : ℝ→ℝ} (hb : 0<b) (hu : 0<u) (hx : x<a) :
    let v := rootSheet a u (x:ℂ) (curvedRoot a b χ (x:ℂ))
    v≠0 ∧ 1-v∈Complex.slitPlane := by
  intro v
  let T := curvedRoot a b χ (x:ℂ)
  obtain ⟨_,hTneg,hT2⟩ := actual_curvedRoot_real_left_frame_sign (χ:=χ) hb hx
  have hNum : a-x+T.re<0 := by
    by_contra! H
    have H' : 0 ≤ (a-x+T.re)*(a-x-T.re) :=
      mul_nonneg H (by linarith only [hx,hTneg])
    nlinarith only [H',hT2,sq_pos_of_pos hb]
  have hv : v.re<0 := by
    change (((a:ℂ)-(x:ℂ)+T)/(2*(u:ℂ))).re<0
    rw [show (2:ℂ)*(u:ℂ)=((2*u:ℝ):ℂ) by push_cast <;> rfl,Complex.div_ofReal_re]
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
    exact div_neg_of_neg_of_pos hNum (by positivity)
  refine ⟨?_,Complex.mem_slitPlane_iff.mpr (Or.inl ?_)⟩
  · intro H
    rw [H,Complex.zero_re] at hv
    exact (lt_irrefl _ hv)
  · simp only [Complex.sub_re,Complex.one_re]
    linarith only [hv]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_curvedRoot_real_left_frame_sign
#print axioms Nuttall.DeficitI.actual_left_real_frame_rootSheet_guards
