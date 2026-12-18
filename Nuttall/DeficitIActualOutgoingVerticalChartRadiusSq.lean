import Nuttall.DeficitICauchyActualStoppedHOutwardChart
import Nuttall.DeficitICauchyActualChartOutwardAngle

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open scoped Topology
noncomputable section

/-- The actual physical outgoing vertical ray has positive signed
radial-height velocity on the admitted endpoint chart.  The proof
uses only the already checked relative 1/8 inverse jet and its
integrated version, not a stronger small-radius assumption. -/
theorem actual_outgoing_vertical_signed_radial_height_positive
    {Q : Scales} {A z : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool} {t : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ (sideSign tip))
    (ht : 0<t) (hZ : z-A=((sideSign tip*t:ℝ):ℂ)*I)
    (hz : z∈closedBall A Q.R) (hModel : F z∈closedBall (0:ℂ) Q.S) :
    0 < sideSign tip * (Z₁ (F z)*F z).im := by
  let a := Z₁ 0
  let l := F z
  let e := z-A-a*l
  let f := (Z₁ l-a)*l
  have hBack : Z l=z := D.left z hz hModel
  have he : ‖e‖ ≤ (‖a‖/8)*‖l‖ := by
    have h := D.inverse_linear_error_from_tip hModel
    rw [show Z (F z)=z from hBack] at h
    exact h
  have hf : ‖f‖ ≤ (‖a‖/8)*‖l‖ := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (D.relativeFirst l hModel) (norm_nonneg _)
  have hdist : ‖z-A‖=t := by
    rw [hZ]
    cases tip <;> simp [sideSign,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hLen : (7/8:ℝ)*‖a‖*‖l‖ ≤ t := by
    have hT := norm_sub_le (z-A) e
    have hEq : z-A-e=a*l := by dsimp only [e]; ring
    rw [hEq,norm_mul,hdist] at hT
    linarith only [hT,he]
  have he' : |e.im| ≤ (‖a‖/8)*‖l‖ := (Complex.abs_im_le_norm e).trans he
  have hf' : |f.im| ≤ (‖a‖/8)*‖l‖ := (Complex.abs_im_le_norm f).trans hf
  have hV : Z₁ l * l = (z-A)+f-e := by dsimp only [f,e]; ring
  change 0 < sideSign tip * (Z₁ l * l).im
  rw [hV,Complex.sub_im,Complex.add_im,hZ,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero]
  cases tip
  · simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul]
    linarith only [hLen,(abs_le.mp he').1,(abs_le.mp hf').2,ht]
  · simp only [sideSign,if_true,one_mul]
    linarith only [hLen,(abs_le.mp he').2,(abs_le.mp hf').1,ht]

/-- Actual forward vertical curve on the same certified chart has
strictly positive derivative of normSq, including the full open
outgoing tip-to-circle segment when admitted. -/
theorem actual_outgoing_vertical_chart_radiusSq_derivative_positive
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool} {t : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ (sideSign tip)) (ht : 0<t) :
    let w := fun s : ℝ => A+((sideSign tip*s:ℝ):ℂ)*I
    let g := fun s : ℝ => F (w s)
    w t∈closedBall A Q.R → g t∈closedBall (0:ℂ) Q.S →
    ∃ v>0, HasDerivAt (fun s : ℝ => Complex.normSq (g s)) v t := by
  intro w g hw hg
  have hBack : Z (g t)=w t := D.left _ hw hg
  let a := Z₁ (g t)
  have hsgn : 0 < sideSign tip * (a*g t).im := by
    apply actual_outgoing_vertical_signed_radial_height_positive D ht _ hw hg
    dsimp only [w]
    ring
  have ha : a≠0 := by
    intro he
    rw [he,zero_mul,Complex.zero_im,mul_zero] at hsgn
    exact (lt_irrefl _) hsgn
  have hA : F₁ (w t) = a⁻¹ := by
    have h := (D.inverse (g t) hg).2
    rw [hBack] at h
    change a = _ at h
    have he := congrArg (fun z : ℂ => z⁻¹) h
    rw [inv_inv] at he
    exact he.symm
  have hWs : HasDerivAt w (((sideSign tip:ℝ):ℂ)*I) t := by
    have hid : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have hd := ((hid.const_mul ((sideSign tip:ℝ):ℂ)).mul_const I).const_add A
    simpa only [w,Complex.ofReal_mul,mul_one] using hd
  let g' := a⁻¹*(((sideSign tip:ℝ):ℂ)*I)
  have hG : HasDerivAt g g' t := by
    have h := (D.forward (w t) hw).1.comp t hWs
    simpa only [g,g',Function.comp_def,hA] using h
  have hRe : HasDerivAt (fun s : ℝ => (g s).re) g'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG
  have hIm : HasDerivAt (fun s : ℝ => (g s).im) g'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hG
  let v := ((g t).re*g'.re+(g t).im*g'.im)*2
  have hd : HasDerivAt (fun s : ℝ => Complex.normSq (g s)) v t := by
    convert (hRe.mul hRe).add (hIm.mul hIm) using 1
    · funext x
      exact Complex.normSq_apply _
    · dsimp only [v]
      ring
  have hEq : v = 2*(sideSign tip*(a*g t).im)/Complex.normSq a := by
    dsimp only [v,g']
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero,
      Complex.inv_re,Complex.inv_im]
    ring
  refine ⟨v,?_,hd⟩
  rw [hEq]
  exact div_pos (mul_pos (by norm_num) hsgn) (Complex.normSq_pos.mpr ha)


/-- The same outgoing physical chart provides all radius and sign
inputs for the existing local vertical H completion, on a true
open interval. Guards are the already used strict physical-chart
angle bounds, unchanged from the original contour. -/
theorem actual_outgoing_vertical_chart_regular_radius_packet
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool} {ρ μ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ (sideSign tip))
    (hρ : 0<ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hμ : 0<μ) (hAxis : μ*‖Z₁ 0‖≤(-Z₁ 0).re)
    (hSmall : Q.K*(2*ρ)<μ/Q.V) :
    let w := fun t : ℝ => A+((sideSign tip*t:ℝ):ℂ)*I
    let g := fun t : ℝ => F (w t)
    ∀ t∈Ioo 0 (2*ρ),
      g t∈ball (0:ℂ) Q.S ∧ 0<(g t).re ∧ sideSign tip*(g t).im<0 ∧
      Z (g t)=w t ∧ 0<sideSign tip*(Z₁ (g t)*g t).im ∧
      (∀ᶠ s : ℝ in 𝓝 t, ContinuousAt g s ∧ Z (g s)=w s ∧
        ∃ k>0, HasDerivAt (fun v => Complex.normSq (g v)) k s) := by
  intro w g t ht
  have hS₀ : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hFA : F A=0 := by simpa only [D.zero] using D.right 0 (mem_closedBall_self hS₀.le)
  have hDist (s : ℝ) (hs : s∈Ioo 0 (2*ρ)) : ‖w s-A‖=s := by
    unfold w
    rw [add_sub_cancel_left]
    cases tip <;> simp [sideSign,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
  have hWP (s : ℝ) (hs : s∈Ioo 0 (2*ρ)) : w s∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,hDist s hs]
    exact hs.2.le.trans hR
  have hGP (s : ℝ) (hs : s∈Ioo 0 (2*ρ)) : g s∈ball (0:ℂ) Q.S := by
    have h := (convex_closedBall A Q.R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (D.forward x hx).1.hasDerivWithinAt)
      (fun x hx => (D.forward x hx).2.1)
      (mem_closedBall_self (le_trans (by positivity : 0≤2*ρ) hR)) (hWP s hs)
    rw [hFA,sub_zero,hDist s hs] at h
    rw [mem_ball,dist_zero_right]
    exact h.trans_lt ((mul_lt_mul_of_pos_left hs.2 Q.U_pos).trans_le hS)
  have hEq (s : ℝ) : w s-A=((sideSign tip*s:ℝ):ℂ)*I := by dsimp only [w]; ring
  have hBack (s : ℝ) (hs : s∈Ioo 0 (2*ρ)) : Z (g s)=w s :=
    D.left _ (hWP s hs) (ball_subset_closedBall (hGP s hs))
  have hG (s : ℝ) (hs : s∈Ioo 0 (2*ρ)) : ContinuousAt g s := by
    have hwC : Continuous w := by unfold w; fun_prop
    exact ((D.forward _ (hWP s hs)).1.continuousAt).comp hwC.continuousAt
  have hre := (D.outward_vertical_forward_re ht.1 (hEq t) (hWP t ht)
    (ball_subset_closedBall (hGP t ht))).2
  have him := D.outward_vertical_signed_im_negative hμ hAxis hR hSmall ht
  have hGrow := actual_outgoing_vertical_signed_radial_height_positive D ht.1 (hEq t)
    (hWP t ht) (ball_subset_closedBall (hGP t ht))
  refine ⟨hGP t ht,hre,him,hBack t ht,hGrow,?_⟩
  have hN : ∀ᶠ s : ℝ in 𝓝 t, s∈Ioo 0 (2*ρ) := Ioo_mem_nhds ht.1 ht.2
  filter_upwards [hN] with s hs
  exact ⟨hG s hs,hBack s hs,actual_outgoing_vertical_chart_radiusSq_derivative_positive
    D hs.1 (hWP s hs) (ball_subset_closedBall (hGP s hs))⟩

end
end Nuttall.DeficitI
