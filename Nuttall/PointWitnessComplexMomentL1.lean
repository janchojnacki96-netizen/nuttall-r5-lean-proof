import Nuttall.PointWitnessComplexMomentEnvelope
import Nuttall.FourierExponentialL1

namespace Nuttall

open Set MeasureTheory
open scoped Topology

private theorem continuous_phiWitnessComplex_line (t y : ℝ) (hy : |y| ≤ 1/4) :
    Continuous (fun x : ℝ => phiWitnessComplex ((t:ℂ)+((x:ℂ)+(y:ℂ)*Complex.I))) := by
  let z (x : ℝ) : ℂ := (t:ℂ)+((x:ℂ)+(y:ℂ)*Complex.I)
  have hc : Continuous z := by dsimp [z]; fun_prop
  have hre (x : ℝ) : (z x).re = t+x := by
    simp [z,Complex.add_re,Complex.mul_re]
  have him (x : ℝ) : (z x).im = y := by
    simp [z,Complex.add_im,Complex.mul_im]
  apply continuous_iff_continuousAt.mpr
  intro x
  let U := Ioo (x-1) (x+1)
  have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hmap : MapsTo z U {w | t+x-1 ≤ w.re ∧ w.re ≤ t+x+1 ∧ |w.im| ≤ 1/4} := by
    intro w hw
    change x-1 < w ∧ w < x+1 at hw
    change _ ≤ (z w).re ∧ (z w).re ≤ _ ∧ |(z w).im| ≤ _
    rw [hre,him]
    exact ⟨by linarith only [hw.1],by linarith only [hw.2],hy⟩
  exact ((continuousOn_phiWitnessComplex_rect (t+x-1) (t+x+1)).comp hc.continuousOn hmap).continuousAt hU

/-- Entire horizontal lines inside or on the witness strip have a
uniform L¹ budget, with explicit constants for the paper's two shifts. -/
theorem witness_complexMoment_line_L1
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hy : |y| ≤ 1/4) (s : ℕ) :
    let f (x : ℝ) := witnessComplexMoment t L s ((x:ℂ)+(y:ℂ)*Complex.I)
    Integrable f ∧ (∫ x, ‖f x‖) ≤ 6840*Real.exp (L*(13/4)) := by
  let z (x : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
  let f (x : ℝ) := witnessComplexMoment t L s (z x)
  let A := 228*Real.exp (L*(13/4+t))
  let C := 228*Real.exp (-60000+L*(t+1/4))
  let B := C*Real.exp t
  have hre (x : ℝ) : (z x).re = x := by simp [z,Complex.add_re,Complex.mul_re]
  have him (x : ℝ) : |(z x).im| ≤ 1/4 := by simpa [z,Complex.add_im,Complex.mul_im] using hy
  have hf : Continuous f := by
    exact (continuous_phiWitnessComplex_line t y hy).mul (by unfold z; fun_prop)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  have hCA : C ≤ A := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [hL]
  have hBA : B ≤ A := by
    dsimp [B,C,A]
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    nlinarith only [hL,ht']
  have hcompact (x : ℝ) : ‖f x‖ ≤ A := by
    by_cases H : |t+x| ≤ 3
    · exact witness_complexMoment_compact_le hpar ht hL s (him x) (by rwa [hre])
    · have h₀ := witness_complexMoment_exterior_le hpar ht hL hL' s (him x)
          (by rw [hre]; exact (lt_of_not_ge H).le)
      refine h₀.trans ?_
      calc
        _ ≤ C*1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) hC
        _ ≤ _ := by simpa only [mul_one] using hCA
  have houter (x : ℝ) (hx : x ∉ Icc (-4:ℝ) 4) : ‖f x‖ ≤ B*Real.exp (-|x|) := by
    have H : 3 ≤ |t+x| := by
      by_contra! h
      change ¬ ((-4:ℝ) ≤ x ∧ x ≤ 4) at hx
      have ha := abs_lt.mp h
      exact hx ⟨by linarith only [ht',ha.1],by linarith only [ht,ha.2]⟩
    have h₀ := witness_complexMoment_exterior_le hpar ht hL hL' s (him x) (by rwa [hre])
    have hab : |x| ≤ |t+x|+t := by
      simpa only [show t+x+-t=x by ring,abs_neg,abs_of_nonneg ht] using abs_add_le (t+x) (-t)
    refine h₀.trans ?_
    rw [hre]
    calc
      _ ≤ C*Real.exp (t-|x|) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hab])) hC
      _ = _ := by
        change C*Real.exp (t-|x|) = (C*Real.exp t)*Real.exp (-|x|)
        rw [show t-|x| = t+(-|x|) by ring,Real.exp_add]
        dsimp [C]
        ring
  have hI := integrable_norm_integral_le_of_box_exp f hf.aestronglyMeasurable
    (R := 4) (by norm_num) hA hB (fun x _ => hcompact x) houter
  refine ⟨hI.1,hI.2.trans ?_⟩
  have hAE : A ≤ 684*Real.exp (L*(13/4)) := by
    dsimp [A]
    rw [mul_add,Real.exp_add]
    have hE : Real.exp (L*t) ≤ 3 :=
      (Real.exp_le_exp.mpr htL).trans Real.exp_one_lt_three.le
    nlinarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ Real.exp (L*(13/4)) by positivity)]
  linarith only [hBA,hAE]

#print axioms witness_complexMoment_line_L1

end Nuttall
