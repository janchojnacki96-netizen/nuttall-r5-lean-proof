import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Exact D7 comparison at the same model radius. This does not replace
the true outward reference by the point at physical radius ρ. -/
namespace Nuttall.DeficitI

open Complex

noncomputable section

set_option autoImplicit false

private theorem re_principal_airy_phase {l : ℂ} (hl : l≠0) :
    ((-(4/3:ℂ))*l^(3/2:ℂ)).re =
      -((4/3:ℝ)*Real.exp ((3/2:ℝ)*Real.log ‖l‖))*
        Real.cos ((3/2:ℝ)*l.arg) := by
  have H₁ : (3/2:ℂ)=((3/2:ℝ):ℂ) := by push_cast <;> rfl
  have H₂ : -(4/3:ℂ)=((-(4/3):ℝ):ℂ) := by push_cast <;> rfl
  have hRe : (Complex.log l*((3/2:ℝ):ℂ)).re = (3/2:ℝ)*Real.log ‖l‖ := by
    simp [Complex.mul_re,Complex.log_re,mul_comm]
  have hIm : (Complex.log l*((3/2:ℝ):ℂ)).im = (3/2:ℝ)*l.arg := by
    simp [Complex.mul_im,Complex.log_im,mul_comm]
  rw [H₁,H₂,Complex.cpow_def_of_ne_zero hl,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re,hRe,hIm]
  ring

/-- On the true wedge, the signed argument of the actual circle point
is between the signed argument of its equal-model-radius outward
reference and zero. Provided these two phases are the same actual
principal cubic, strict negativity at the outward reference alone
places the comparison in the monotonic interval of cosine. This is
the exact real-part inequality required by the positive D7 exit
shear, not by the two downward-exponential oblique jumps. -/
theorem d7_true_shift_phase_re_le_matching_reference
    {l lRef φ φRef : ℂ} {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hl : l≠0) (hlRef : lRef≠0)
    (hN : ‖l‖=‖lRef‖)
    (hW : σ*lRef.arg≤σ*l.arg) (hZero : σ*l.arg≤0)
    (hφ : φ= -(4/3:ℂ)*l^(3/2:ℂ))
    (hφRef : φRef= -(4/3:ℂ)*lRef^(3/2:ℂ)) (hRefNeg : φRef.re<0) :
    φ.re≤φRef.re := by
  let a := σ*lRef.arg
  let θ := σ*l.arg
  let K := (4/3:ℝ)*Real.exp ((3/2:ℝ)*Real.log ‖lRef‖)
  have hK : 0<K := mul_pos (by norm_num) (Real.exp_pos _)
  have hCos (x : ℝ) : Real.cos ((3/2:ℝ)*(σ*x))=Real.cos ((3/2:ℝ)*x) := by
    rcases hσ with h|h <;> simp [h,mul_neg]
  have hRefEq : φRef.re= -K*Real.cos ((3/2:ℝ)*a) := by
    rw [hφRef,re_principal_airy_phase hlRef]
    simp only [K,a,hCos]
  have hEq : φ.re= -K*Real.cos ((3/2:ℝ)*θ) := by
    rw [hφ,re_principal_airy_phase hl,hN]
    simp only [K,θ,hCos]
  have haLo : -Real.pi≤a := by
    rcases hσ with h|h
    · simpa [a,h] using (Complex.neg_pi_lt_arg lRef).le
    · simp only [a,h,neg_one_mul,neg_le_neg_iff]
      exact Complex.arg_le_pi _
  have hCa : 0<Real.cos ((3/2:ℝ)*a) := by
    by_contra! H
    have H' := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hK.le) H
    rw [hRefEq] at hRefNeg
    exact (not_le_of_gt hRefNeg) H'
  have ha : -Real.pi/3<a := by
    by_contra! H
    have hL : Real.pi/2≤ -((3/2:ℝ)*a) := by linarith only [H]
    have hU : -((3/2:ℝ)*a)≤Real.pi+Real.pi/2 := by linarith only [haLo]
    have hBad := Real.cos_nonpos_of_pi_div_two_le_of_le hL hU
    rw [Real.cos_neg] at hBad
    exact (not_le_of_gt hCa) hBad
  have h₀ : 0≤ -((3/2:ℝ)*θ) := by linarith only [show θ≤0 from hZero]
  have h₁ : -((3/2:ℝ)*a)≤Real.pi := by linarith only [ha,Real.pi_pos]
  have h₂ : -((3/2:ℝ)*θ)≤ -((3/2:ℝ)*a) := by linarith only [show a≤θ from hW]
  have H := Real.cos_le_cos_of_nonneg_of_le_pi h₀ h₁ h₂
  simp only [Real.cos_neg] at H
  rw [hEq,hRefEq]
  exact mul_le_mul_of_nonpos_left H (neg_nonpos.mpr hK.le)

end

#print axioms Nuttall.DeficitI.d7_true_shift_phase_re_le_matching_reference

end Nuttall.DeficitI
