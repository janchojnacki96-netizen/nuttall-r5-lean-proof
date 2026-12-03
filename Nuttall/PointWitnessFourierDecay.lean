import Nuttall.PointWitnessComplexContourFacts
import Nuttall.PointWitnessComplexMomentL1
import Nuttall.FourierWholeLineShift

namespace Nuttall

open Set Complex MeasureTheory Filter
open scoped Topology Interval

private theorem abs_le_of_mem_uIcc_zero {x h : ℝ} (hx : x ∈ uIcc 0 h) :
    |x| ≤ |h| := by
  change min 0 h ≤ x ∧ x ≤ max 0 h at hx
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg h)) (neg_abs_le h)).trans hx.1,
    hx.2.trans (max_le (abs_nonneg h) (le_abs_self h))⟩

/-- Exponential Fourier decay of the actual scaled-theta contour
integrand, conditional only on agreement of its real-axis values
under reflection. No Fourier quadrature identity is assumed. -/
theorem norm_witness_fourier_transform_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (s : ℕ) (ω : ℝ) :
    ‖∫ x : ℝ, witnessComplexMoment t L s (x:ℂ)*fourierWitnessPhase ω (x:ℂ)‖ ≤
      (6840*Real.exp (L*(13/4)))*Real.exp (-|ω|/4) := by
  let h : ℝ := if 0 ≤ ω then -(1/4) else 1/4
  have hh : |h| ≤ 1/4 := by dsimp [h]; split <;> norm_num
  have hω : ω*h = -|ω|/4 := by
    by_cases H : 0 ≤ ω
    · simp [h,H,abs_of_nonneg H] <;> ring
    · have H' : ω ≤ 0 := le_of_lt (lt_of_not_ge H)
      simp [h,H,abs_of_nonpos H'] <;> ring
  let F := witnessComplexMoment t L s
  let G (z : ℂ) := F z * fourierWitnessPhase ω z
  have hC (R : ℝ) (_hR : 0 ≤ R) : ContinuousOn G (Icc (-R) R ×ℂ uIcc 0 h) :=
    (continuousOn_witnessComplexMoment_rect t L s hh).mul
      (by unfold fourierWitnessPhase; fun_prop)
  have hD (R : ℝ) (_hR : 0 ≤ R) :
      DifferentiableOn ℂ G (Ioo (-R) R ×ℂ Ioo (min 0 h) (max 0 h)) := by
    intro z hz
    have H := (Complex.mem_reProdIm.mp hz).2
    have h₁ : -(1/4:ℝ) ≤ min 0 h :=
      (neg_le_neg hh).trans (le_min (neg_nonpos.mpr (abs_nonneg h)) (neg_abs_le h))
    have h₂ : max 0 h ≤ (1/4:ℝ) := (max_le (abs_nonneg h) (le_abs_self h)).trans hh
    have him : |z.im| < (1/4:ℝ) := abs_lt.mpr ⟨h₁.trans_lt H.1,H.2.trans_le h₂⟩
    exact ((analyticOnNhd_witnessComplexMoment_strip t L s z him).differentiableAt.mul
      (by unfold fourierWitnessPhase; fun_prop)).differentiableWithinAt
  have hLine (y : ℝ) (hy : |y| ≤ (1/4:ℝ)) :
      Integrable (fun x : ℝ => G ((x:ℂ)+(y:ℂ)*I)) := by
    obtain ⟨hf,_⟩ := witness_complexMoment_line_L1 hpar ht ht' hL hL' htL hy s
    have hm : AEStronglyMeasurable (fun x : ℝ => fourierWitnessPhase ω ((x:ℂ)+(y:ℂ)*I)) volume :=
      (show Continuous _ by unfold fourierWitnessPhase; fun_prop).aestronglyMeasurable
    refine (hf.norm.mul_const (Real.exp (ω*y))).mono'
      (hf.aestronglyMeasurable.mul hm) (Eventually.of_forall fun x => ?_)
    dsimp [G,F]
    simp only [norm_mul,norm_fourierWitnessPhase,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add,le_refl]
  let C := (228*Real.exp (-60000+L*(t+1/4)+t))*Real.exp (|ω|/4)
  have hEdge (R : ℝ) (hR : 4 ≤ R) (x y : ℝ) (hx : |x| = R)
      (hy : y ∈ uIoc (0:ℝ) h) : ‖G ((x:ℂ)+(y:ℂ)*I)‖ ≤ C*Real.exp (-R) := by
    have hy' := (abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)).trans hh
    have h₀ := witness_complexMoment_vertical_le hpar ht ht' hL hL' hy' hx hR s
    have H : ω*y ≤ |ω|/4 := by
      calc
        ω*y ≤ |ω*y| := le_abs_self _
        _ = |ω| *|y| := abs_mul _ _
        _ ≤ |ω| *(1/4) := mul_le_mul_of_nonneg_left hy' (abs_nonneg _)
        _ = _ := by ring
    have h₁ : ‖fourierWitnessPhase ω ((x:ℂ)+(y:ℂ)*I)‖ ≤ Real.exp (|ω|/4) := by
      rw [norm_fourierWitnessPhase]
      simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add] using Real.exp_le_exp.mpr H
    rw [show G ((x:ℂ)+(y:ℂ)*I) = F ((x:ℂ)+(y:ℂ)*I)*fourierWitnessPhase ω ((x:ℂ)+(y:ℂ)*I) by rfl,norm_mul]
    exact (mul_le_mul h₀ h₁ (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)
  have hLim : Tendsto (fun R : ℝ => C*Real.exp (-R)) atTop (𝓝 0) := by
    have H₀ : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
    simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_atBot.comp H₀).const_mul C
  have hreal : Integrable (fun x : ℝ => G (x:ℂ)) := by simpa using hLine 0 (by norm_num)
  have hshift := fourier_wholeLine_shift_eq G h hC hD hreal (hLine h hh) 4
    (fun R => C*Real.exp (-R)) (fun R => C*Real.exp (-R))
    (fun R hR y hy => hEdge R hR (-R) y (by rw [abs_neg,abs_of_nonneg (by linarith)]) hy)
    (fun R hR y hy => hEdge R hR R y (abs_of_nonneg (by linarith)) hy) hLim hLim
  change ‖∫ x : ℝ, G (x:ℂ)‖ ≤ _
  rw [hshift]
  exact norm_fourier_shifted_phase_integral_decay F
    (witness_complexMoment_line_L1 hpar ht ht' hL hL' htL hh s).2 hω

#print axioms norm_witness_fourier_transform_le

end Nuttall
