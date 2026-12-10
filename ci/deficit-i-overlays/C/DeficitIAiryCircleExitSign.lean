import Nuttall.DeficitIPhysicalPhaseExteriorRay

/-! The physical upper vertical exit is strictly below the auxiliary
positive chart ray. This fixes the sign of the §8 exit shear. -/

namespace Nuttall.DeficitI.AiryCircleExitSign

open Complex Set MeasureTheory
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- The rational part is strictly negative imaginary for any point in
the upper half-plane. The integral part is nonpositive even at a=0. -/
theorem phaseM_im_neg_upper {u h R ε : ℝ} {w : ℂ}
    (hu : 0<u) (hR : 0<R) (he : 0≤ε) (hw : 0<w.im) :
    (phaseM u h R ε w).im<0 := by
  let D := phaseDenom u h w
  have hDim (t : ℝ) : (D t).im=t*w.im := by simp [D,phaseDenom,Complex.mul_im]
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : D t≠0 := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · simp [← h,D,phaseDenom,hu.ne']
    · intro hz
      have H := hDim t
      rw [hz,Complex.zero_im] at H
      exact (mul_pos h hw).ne' H.symm
  have hc : ContinuousOn D (Icc (0:ℝ) 1) := by unfold D phaseDenom; fun_prop
  have hi : IntervalIntegrable (fun t => (D t)⁻¹) volume 0 1 :=
    (hc.inv₀ hD).intervalIntegrable_of_Icc (by norm_num)
  let J : ℂ := ∫ t in (0:ℝ)..1, (D t)⁻¹
  have him : J.im=∫ t in (0:ℝ)..1, ((D t)⁻¹).im := by
    symm
    simpa only [J,Complex.imCLM_apply] using Complex.imCLM.intervalIntegral_comp_comm hi
  have hj : J.im≤0 := by
    have H : 0≤∫ t in (0:ℝ)..1, -((D t)⁻¹).im := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      rw [Complex.inv_im,hDim,neg_div,neg_neg]
      exact div_nonneg (mul_nonneg ht.1 hw.le) (Complex.normSq_nonneg _)
    rw [intervalIntegral.integral_neg,← him] at H
    exact neg_nonneg.mp H
  have hw0 : w≠0 := by intro H; rw [H,Complex.zero_im] at hw; linarith
  have hwi : w⁻¹.im<0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) (Complex.normSq_pos.mpr hw0)
  change (((2/R:ℝ):ℂ)*w⁻¹+(ε:ℂ)*J).im<0
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) hwi)
    (mul_nonpos_of_nonneg_of_nonpos he hj)

theorem upper_vertical_phase_im_pos {a b u h R lam ε ρ : ℝ}
    (hu : 0<u) (hb : 0<b) (hR : 0<R) (he : 0≤ε) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hs : R=u+h) (hLam : lam=h*(2/R+ε)) :
    (exteriorPhysicalPhase a b u h R lam ε 1 (exteriorPhaseRayPoint a b 1 ρ)).im>0 := by
  let V := exteriorPhaseRayPoint a b 1
  let Φ := exteriorPhysicalPhase a b u h R lam ε 1
  let f := fun t : ℝ => (Φ (V t)).im
  have hσ : (1:ℝ)=1 ∨ (1:ℝ)= -1 := Or.inl rfl
  have hV : Continuous V := by unfold V exteriorPhaseRayPoint; fun_prop
  have hc : ContinuousOn f (Icc 0 ρ) := by
    intro t ht
    exact (Complex.continuous_im.continuousAt.comp
      ((exteriorPhysicalPhase_continuousAt_ray hu hb ht.1 hσ).comp hV.continuousAt)).continuousWithinAt
  have hzero : f 0=0 := by
    unfold f Φ V
    rw [exteriorPhysicalPhase_tip_zero hb hσ,Complex.zero_im]
  have hm : StrictMonoOn f (Icc 0 ρ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 ρ) hc
    intro t ht
    rw [interior_Icc] at ht
    let W (z : ℂ) := (a:ℂ)+((b:ℂ)+z)*I
    have H₀ (s : ℝ) : W (s:ℂ)=V s := by simp [W,V,exteriorPhaseRayPoint]
    have hW : HasDerivAt W I (t:ℂ) := by
      simpa only [W,one_mul] using
        (((hasDerivAt_id' (t:ℂ)).const_add (b:ℂ)).mul_const I).const_add (a:ℂ)
    have hP := exteriorPhysicalPhase_hasDerivAt_ray hu hb ht.1 hσ hR ha hb₂ hs hLam
    have H := (hP.comp_of_eq (t:ℂ) hW (H₀ t).symm).comp_ofReal
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    have hDer :
        HasDerivAt f (-(Real.sqrt (t*(2*b+t)))*(phaseM u h R ε (V t)).im) t := by
      have hRr := exteriorPhaseRoot_ray (a:=a) hσ hb ht.1.le
      change HasDerivAt (fun s : ℝ => (Φ (W (s:ℂ))).im)
        ((exteriorPhaseRoot a b 1 (V t)*phaseM u h R ε (V t)*I)).im t at H'
      rw [show exteriorPhaseRoot a b 1 (V t)*phaseM u h R ε (V t)*I =
          -((Real.sqrt (t*(2*b+t)):ℝ):ℂ)*phaseM u h R ε (V t) by
           rw [hRr,Complex.ofReal_one,one_mul]; linear_combination
             (↑(Real.sqrt (t*(2*b+t))) * phaseM u h R ε (V t)) * Complex.I_sq] at H'
      simpa only [H₀,← show (fun s : ℝ => (Φ (V s)).im)=f from rfl,Complex.mul_im,Complex.neg_re,
        Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,add_zero] using H'
    rw [hDer.deriv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.sqrt_pos_of_pos (mul_pos ht.1 (by linarith only [hb,ht.1]))))
      (phaseM_im_neg_upper hu hR he (by simp [V,exteriorPhaseRayPoint,Complex.mul_im]; linarith only [hb,ht.1]))
  have H := hm (show (0:ℝ)∈Icc 0 ρ from ⟨le_rfl,hρ.le⟩) ⟨hρ.le,le_rfl⟩ hρ
  rwa [hzero] at H

/-- Exact C44 phase normalization and right-chart clearance fix the
required negative upper model angle. -/
theorem upper_exit_arg_neg_of_phase {l φ : ℂ}
    (hl : 0<l.re) (hφ : φ=-(4/3:ℂ)*l^(3/2:ℂ)) (hi : 0<φ.im) : l.arg<0 := by
  have harg := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hl))
  have hz : l≠0 := by intro e; rw [e,Complex.zero_re] at hl; linarith
  by_contra! h
  have H₀ : 0≤(3/2:ℝ)*l.arg := by positivity
  have H₁ : (3/2:ℝ)*l.arg≤Real.pi := by
    linarith only [(abs_lt.mp harg).2,Real.pi_pos]
  rw [hφ,Complex.cpow_def_of_ne_zero hz,Complex.mul_im,Complex.exp_im] at hi
  have E : (Complex.log l * (3/2:ℂ)).im=(3/2:ℝ)*l.arg := by
    rw [show (3/2:ℂ)=((3/2:ℝ):ℂ) by norm_num]
    simp [Complex.mul_im,Complex.log_im,mul_comm]
  rw [E] at hi
  simp only [show (-(4/3:ℂ))=((-(4/3:ℝ):ℝ):ℂ) by norm_num,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hi
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi H₀ H₁)))) hi

end
end Nuttall.DeficitI.AiryCircleExitSign

#print axioms Nuttall.DeficitI.AiryCircleExitSign.phaseM_im_neg_upper
#print axioms Nuttall.DeficitI.AiryCircleExitSign.upper_vertical_phase_im_pos
#print axioms Nuttall.DeficitI.AiryCircleExitSign.upper_exit_arg_neg_of_phase
