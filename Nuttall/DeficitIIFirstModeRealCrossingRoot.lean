import Nuttall.DeficitIActualLeftRealFrameRoot
import Mathlib.Topology.Order.IntermediateValue

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation CurvedRoot LowerEndpointGraph
noncomputable section

/-- On the real line to the left of the actual crossing χ(0), the
continued curved root cannot lose its negative sign at the artificial
old slit Re w = a. No sign hypothesis on a is needed. -/
theorem firstMode_curvedRoot_real_left_of_actual_crossing
    {a b x : ℝ} {χ : ℝ → ℝ} (hb : 0 < b)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hx : x < χ 0) :
    let T := curvedRoot a b χ (x:ℂ)
    T.re < 0 ∧ T.re^2=(x-a)^2+b^2 := by
  let T (t : ℝ) := curvedRoot a b χ (t:ℂ)
  have hSqR (t : ℝ) : (T t).re^2=(t-a)^2+b^2 := by
    have hTip (y : ℝ) (hy : y ≠ 0) : (t:ℂ) ≠ cartPoint a y := by
      intro he
      exact hy (by simpa only [cartPoint_im,Complex.ofReal_im] using (congrArg Complex.im he).symm)
    have hSq : (T t)^2=((t:ℂ)-(a:ℂ))^2+(b:ℂ)^2 := by
      rw [show (T t)^2=((t:ℂ)-cartPoint a b)*((t:ℂ)-cartPoint a (-b)) from
        curvedRoot_square (hTip b hb.ne') (hTip (-b) (neg_ne_zero.mpr hb.ne'))]
      unfold cartPoint
      simp only [Complex.ofReal_neg]
      linear_combination -((b:ℂ)^2)*Complex.I_sq
    have hSr := congrArg Complex.re hSq
    have hSi := congrArg Complex.im hSq
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,mul_zero,
      zero_mul,zero_add,add_zero] at hSr hSi
    have hTi : (T t).im=0 := by
      by_contra hne
      have hP : (T t).re*(T t).im=0 := by linarith only [hSi]
      have hZ : (T t).re=0 := (mul_eq_zero.mp hP).resolve_right hne
      rw [hZ,zero_mul] at hSr
      nlinarith only [hSr,sq_nonneg (T t).im,sq_nonneg (t-a),sq_pos_of_pos hb]
    simpa only [hTi,mul_zero,sub_zero,pow_two] using hSr
  let l := min (a-1) x
  have hlx : l ≤ x := min_le_right _ _
  have hla : l < a := (min_le_left _ _).trans_lt (by linarith)
  have hlNeg := (actual_curvedRoot_real_left_frame_sign (χ:=χ) hb hla).2.1
  have hCont : ContinuousOn (fun t : ℝ => (T t).re) (Icc l x) := by
    intro t ht
    have htχ : t < χ 0 := ht.2.trans_lt hx
    have hOff : (t:ℂ) ∉ curvedCut b χ := by
      intro H
      change (t:ℂ).im ∈ Icc (-b) b ∧ (t:ℂ).re=χ (t:ℂ).im at H
      exact htχ.ne (by simpa only [Complex.ofReal_re,Complex.ofReal_im] using H.2)
    have hT := (curvedRoot_holomorphic hb hχ hEnds.1 hEnds.2 hRight (t:ℂ) hOff).continuousAt
    exact (Complex.continuous_re.continuousAt.comp (hT.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  refine ⟨?_,hSqR x⟩
  by_contra! h
  obtain ⟨t,_,ht₀⟩ := (intermediate_value_Icc hlx hCont)
    (show (0:ℝ) ∈ Icc (T l).re (T x).re from ⟨hlNeg.le,h⟩)
  change (T t).re = 0 at ht₀
  nlinarith only [hSqR t,ht₀,sq_nonneg (t-a),sq_pos_of_pos hb]

/-- Guard for the integer gauge on the whole left side of the actual
real crossing, including nonpositive points with a ≤ Re w. -/
theorem firstMode_real_left_sheet_guards
    {a b u x : ℝ} {χ : ℝ → ℝ} (hb : 0 < b) (hu : 0 < u)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hx : x < χ 0) :
    let v := rootSheet a u (x:ℂ) (curvedRoot a b χ (x:ℂ))
    v ≠ 0 ∧ 1-v ∈ Complex.slitPlane := by
  intro v
  let T := curvedRoot a b χ (x:ℂ)
  obtain ⟨hTneg,hT2⟩ := firstMode_curvedRoot_real_left_of_actual_crossing hb hχ hEnds hRight hx
  have hNum : a-x+T.re < 0 := by
    by_cases h : a-x < 0
    · linarith
    · by_contra! H
      have H' : 0 ≤ (a-x+T.re)*(a-x-T.re) :=
        mul_nonneg H (by linarith only [le_of_not_gt h,hTneg])
      nlinarith only [H',hT2,sq_pos_of_pos hb]
  have hv : v.re < 0 := by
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
end Nuttall.DeficitII
