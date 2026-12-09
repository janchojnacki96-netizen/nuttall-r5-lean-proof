import Nuttall.PointWitnessComplexSeries
import Nuttall.PointWitnessComplexParity
import Mathlib.Analysis.Convex.Basic

namespace Nuttall

open Set

/-- Evenness of the complex theta extension on the *closed* contour
strip follows from real evenness and a continuity argument on radial
segments up to its two boundary lines. -/
theorem phiWitnessComplex_even_on_strip
    (hreal : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {z : ℂ} (hz : |z.im| ≤ 1/4) :
    phiWitnessComplex (-z) = phiWitnessComplex z := by
  let U : Set ℂ := {w | |w.im| < 1/4}
  have hConv : Convex ℝ U := by
    convert (convex_Ioo (-(1/4):ℝ) (1/4:ℝ)).linear_preimage Complex.imCLM.toLinearMap using 1
    ext w
    change |w.im| < (1/4:ℝ) ↔ -(1/4:ℝ) < w.im ∧ w.im < (1/4:ℝ)
    exact abs_lt
  have hopen : ∀ w ∈ U, phiWitnessComplex (-w) = phiWitnessComplex w :=
    analytic_even_of_real_axis analyticOnNhd_phiWitnessComplex hConv.isPreconnected
      (by change |(0:ℂ).im| < (1/4:ℝ); norm_num)
      (fun w hw => by simpa only [U,mem_setOf_eq,Complex.neg_im,abs_neg] using hw) hreal
  let T : Set ℝ := Icc 0 1
  let Rect : Set ℂ := {w | -|z.re| ≤ w.re ∧ w.re ≤ |z.re| ∧ |w.im| ≤ 1/4}
  have hs_mul (s y : ℝ) (hs : s ∈ T) : |s*y| ≤ |y| := by
    have H := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg y)
    simpa only [abs_mul,abs_of_nonneg hs.1,one_mul] using H
  have hMaps (s : ℝ) (hs : s ∈ T) : s • z ∈ Rect ∧ -(s • z) ∈ Rect := by
    have HR := abs_le.mp (hs_mul s z.re hs)
    have HI := (hs_mul s z.im hs).trans hz
    change (-|z.re| ≤ (s • z).re ∧ (s • z).re ≤ |z.re| ∧ |(s • z).im| ≤ 1/4) ∧
      (-|z.re| ≤ (-(s • z)).re ∧ (-(s • z)).re ≤ |z.re| ∧ |(-(s • z)).im| ≤ 1/4)
    constructor
    · exact ⟨by simpa only [Complex.smul_re,smul_eq_mul] using HR.1,
        by simpa only [Complex.smul_re,smul_eq_mul] using HR.2,
        by simpa only [Complex.smul_im,smul_eq_mul] using HI⟩
    · refine ⟨?_,?_,?_⟩
      · simpa only [Complex.neg_re,Complex.smul_re,smul_eq_mul,neg_le_neg_iff] using HR.2
      · simpa only [Complex.neg_re,Complex.smul_re,smul_eq_mul,neg_le] using HR.1
      · simpa only [Complex.neg_im,Complex.smul_im,smul_eq_mul,abs_neg] using HI
  have hC : ContinuousOn phiWitnessComplex Rect := continuousOn_phiWitnessComplex_rect _ _
  have h1 : Continuous (fun s : ℝ => s • z) := continuous_id.smul continuous_const
  have hL : ContinuousOn (fun s : ℝ => phiWitnessComplex (-(s • z))) T :=
    hC.comp h1.neg.continuousOn (fun s hs => (hMaps s hs).2)
  have hR : ContinuousOn (fun s : ℝ => phiWitnessComplex (s • z)) T :=
    hC.comp h1.continuousOn (fun s hs => (hMaps s hs).1)
  have hOn : EqOn (fun s : ℝ => phiWitnessComplex (-(s • z)))
      (fun s : ℝ => phiWitnessComplex (s • z)) (Ico 0 1) := by
    intro s hs
    apply hopen
    change |(s • z).im| < (1/4:ℝ)
    rw [Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hs.1]
    calc
      _ ≤ s*(1/4:ℝ) := mul_le_mul_of_nonneg_left hz hs.1
      _ < _ := by linarith only [hs.2]
  have hExt := hOn.of_subset_closure hL hR Ico_subset_Icc_self (by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)])
  simpa only [one_smul] using hExt (show (1:ℝ) ∈ T from ⟨by norm_num,le_rfl⟩)

#print axioms phiWitnessComplex_even_on_strip

end Nuttall
