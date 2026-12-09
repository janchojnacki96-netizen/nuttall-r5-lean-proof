import Nuttall.LimitTwoMellinPhase

/-! Uniform small-radius phase loss on the square left detour around
z=0. The bound is also valid for any contour inside the same annulus. -/
namespace Nuttall.LimitTwo

open Complex

private theorem complex_norm_log_le (z : ℂ) :
    ‖Complex.log z‖≤|Real.log ‖z‖|+Real.pi := by
  rw [Complex.log]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Complex.norm_I,mul_one]
  exact add_le_add_right (Complex.abs_arg_le_pi z) _

/-- The logarithmic singularity wins on a sufficiently small annulus,
uniformly for every x in the given compact interval. -/
theorem exists_mellinBasePhase_small_detour (X H : ℝ) (hX : 0≤X) :
    ∃ b : ℝ, 0<b ∧ b≤1/2 ∧ ∀ z : ℂ, b≤‖z‖ → ‖z‖≤2*b →
      ∀ x : ℝ, |x|≤X → (mellinBasePhase z x).re≤H := by
  let h := mellinSaddleHeight
  have hh : 0<h := mellinSaddleHeight_pos
  let M := |Real.log h|+Real.pi+1+X
  have hM : 0≤M := by unfold M; positivity [Real.pi_pos]
  let b := min (1/2) (Real.exp (H-1/2-M/4)/2)
  have hb : 0<b := lt_min (by norm_num) (by positivity)
  have hb₁ : b≤1/2 := min_le_left ..
  have hbL : Real.log (2*b)≤H-1/2-M/4 := by
    have E := mul_le_mul_of_nonneg_left (min_le_right (1/2:ℝ) (Real.exp (H-1/2-M/4)/2))
      (show 0≤(2:ℝ) by norm_num)
    have HE : 2*b≤Real.exp (H-1/2-M/4) := by linarith only [E]
    exact (Real.log_le_log (by positivity) HE).trans_eq (Real.log_exp _)
  refine ⟨b,hb,hb₁,?_⟩
  intro z hz hZ x hx
  let r := ‖z‖
  have hr : 0<r := hb.trans_le hz
  have hr₁ : r≤1 := by linarith only [hZ,hb₁]
  have hLog : |Real.log r|≤|Real.log b| := by
    have H := Real.log_le_log hb hz
    rw [abs_of_nonpos (Real.log_nonpos hr.le hr₁),
      abs_of_nonpos (Real.log_nonpos hb.le (by linarith only [hb₁]))]
    exact neg_le_neg H
  have hbLog : b*|Real.log b|≤1 := by
    have hb₀ : b≤1 := by linarith only [hb₁]
    rw [abs_of_nonpos (Real.log_nonpos hb.le hb₀)]
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at H
    have HG := mul_le_mul_of_nonneg_left H hb.le
    have E : b*(b⁻¹-1)=1-b := by rw [mul_sub,mul_inv_cancel₀ hb.ne',mul_one]
    rw [E] at HG
    linarith only [HG,hb]
  have hscaled : ‖-z/(h:ℂ)‖=r/h := by
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  have hLS : ‖Complex.log (-z/(h:ℂ))‖≤|Real.log b|+|Real.log h|+Real.pi := by
    refine (complex_norm_log_le _).trans ?_
    rw [hscaled,Real.log_div hr.ne' hh.ne']
    have H := (abs_add_le (Real.log r) (-Real.log h))
    rw [← sub_eq_add_neg,abs_neg] at H
    exact add_le_add_left (H.trans (add_le_add_left hLog _)) _
  have hX' : ‖1+(x:ℂ)‖≤1+X := by
    have H := norm_add_le (1:ℂ) (x:ℂ)
    rw [norm_one,Complex.norm_real,Real.norm_eq_abs] at H
    exact H.trans (add_le_add_right hx _)
  have hN : ‖z/4‖≤b/2 := by
    rw [norm_div]
    norm_num
    linarith only [hZ]
  have hL : Real.log r≤Real.log (2*b) := Real.log_le_log hr hZ
  change (Complex.log z-(z/4)*Complex.log (-z/(h:ℂ))+(z/4)*(1+(x:ℂ))).re≤H
  rw [Complex.add_re,Complex.sub_re,Complex.log_re]
  have HF (v : ℂ) : v.re≤‖v‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have HF' (v : ℂ) : -v.re≤‖v‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have HLeft := HF' ((z/4)*Complex.log (-z/(h:ℂ)))
  have HRight := HF ((z/4)*(1+(x:ℂ)))
  rw [norm_mul] at HLeft HRight
  have HL := HLeft.trans (mul_le_mul hN hLS (norm_nonneg _) (by positivity))
  have HR := HRight.trans (mul_le_mul hN hX' (norm_nonneg _) (by positivity))
  have HM : Real.log (2*b)+(b/2)*(|Real.log b|+M)≤H := by
    have E := mul_le_mul_of_nonneg_right hb₁ hM
    linarith only [hbL,hbLog,E]
  change Real.log r≤Real.log (2*b) at hL
  unfold M at HM
  linarith only [hL,HL,HR,HM]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_mellinBasePhase_small_detour
