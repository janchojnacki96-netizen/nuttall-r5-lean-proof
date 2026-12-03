import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Nuttall

open Set MeasureTheory Filter

private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hL : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos (mem_Iic.mp hx),neg_neg]) measurableSet_Iic
  have hR : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by rw [abs_of_nonneg (mem_Ioi.mp hx).le]) measurableSet_Ioi
  exact integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using hL.union hR)

private theorem integral_exp_neg_abs : (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  have hL : (∫ x in Iic (0:ℝ), Real.exp (-|x|)) = 1 :=
    (setIntegral_congr_fun measurableSet_Iic
      (fun x hx => by rw [abs_of_nonpos (mem_Iic.mp hx),neg_neg])).trans integral_exp_Iic_zero
  have hR : (∫ x in Ioi (0:ℝ), Real.exp (-|x|)) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => by rw [abs_of_nonneg (mem_Ioi.mp hx).le])).trans integral_exp_neg_Ioi_zero
  rw [← integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic integrable_exp_neg_abs,
    compl_Iic,hL,hR]
  norm_num

/-- A compact box and an exponential exterior majorant yield a single
whole-line L¹ budget. In particular no unjustified infinite contour
integral is used in changing the Fourier contour. -/
theorem integrable_norm_integral_le_of_box_exp
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    {R A B : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbox : ∀ x ∈ Icc (-R) R, ‖f x‖ ≤ A)
    (houter : ∀ x ∉ Icc (-R) R, ‖f x‖ ≤ B*Real.exp (-|x|)) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ 2*R*A+2*B := by
  let c : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => A)
  let e (x : ℝ) := B*Real.exp (-|x|)
  have hi : Integrable c := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have he : Integrable e := integrable_exp_neg_abs.const_mul B
  have hp (x : ℝ) : 0 ≤ c x + e x := by
    apply add_nonneg _ (by dsimp [e]; positivity)
    by_cases h : x ∈ Icc (-R) R <;> simp [c,h,hA]
  have hk (x : ℝ) : ‖f x‖ ≤ c x+e x := by
    by_cases h : x ∈ Icc (-R) R
    · have h₀ : 0 ≤ e x := by dsimp [e]; positivity
      exact (hbox x h).trans (by simpa only [c,indicator_of_mem h] using le_add_of_nonneg_right h₀)
    · simpa only [c,indicator_of_notMem h,zero_add,e] using houter x h
  have hfi : Integrable f := (hi.add he).mono' hf (Eventually.of_forall hk)
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ∫ x, c x+e x := integral_mono hfi.norm (hi.add he) hk
    _ = _ := by
      rw [integral_add hi he]
      have hC : (∫ x, c x) = (R-(-R))*A := by
        dsimp only [c]
        rw [integral_indicator_const A measurableSet_Icc,Real.volume_real_Icc_of_le (neg_le_self hR),smul_eq_mul]
      have hE : (∫ x, e x) = B*2 := by
        dsimp only [e]
        rw [integral_const_mul,integral_exp_neg_abs]
      rw [hC,hE]
      ring

#print axioms integrable_norm_integral_le_of_box_exp

end Nuttall
