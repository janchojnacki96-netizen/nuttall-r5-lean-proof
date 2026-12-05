import Nuttall.PointWitnessComplexMomentL1
import Nuttall.FourierPeriodizationImages
import Nuttall.FourierTailPeriodizationError
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Nuttall

open MeasureTheory Set

private theorem abs_shift_le_add (t x : ℝ) (ht : 0 ≤ t) :
    |x| ≤ |t+x|+t := by
  simpa only [show t+x+-t=x by ring,abs_neg,abs_of_nonneg ht] using abs_add_le (t+x) (-t)

/-- Transfer the concrete complex moment from the positive real half-line
to one half of its periodization, using the exact strip envelope rather
than an independently assumed truncation bound. -/
theorem norm_witnessComplexMoment_halfline_sub_periodized_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 1 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 6 ≤ T) (hT' : T ≤ 12) (hcut : 3 ≤ T/2-t) (s : ℕ)
    (hg : IntervalIntegrable
      (fun x : ℝ => ∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ))
      volume 0 (T/2)) :
    ‖(∫ x in Ioi (0:ℝ), witnessComplexMoment t L s (x:ℂ)) -
      ∫ x in (0:ℝ)..T/2, ∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ)‖ ≤
      (10:ℝ)^9 * Real.exp (L*13/4) * Real.exp (-60000) := by
  let f (x : ℝ) := witnessComplexMoment t L s (x:ℂ)
  let g (x : ℝ) := ∑' n : ℤ, f (x+(n:ℝ)*T)
  let C := (228:ℝ)*Real.exp (-60000+L*(t+1/4)+t)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hTp : 0 < T := by linarith
  have henv (x : ℝ) (hx : T/2 ≤ |x|) : ‖f x‖ ≤ C*Real.exp (-|x|) := by
    have H := abs_shift_le_add t x ht
    have hw : 3 ≤ |t+x| := by linarith only [hcut,hx,H]
    have h := witness_complexMoment_exterior_le hpar ht (by linarith : 0 ≤ L) hL' s
      (z:=(x:ℂ)) (by simp) (by simpa only [Complex.ofReal_re] using hw)
    change ‖f x‖ ≤ _ at h
    refine h.trans ?_
    rw [Complex.ofReal_re]
    calc
      _ ≤ (228*Real.exp (-60000+L*(t+1/4)))*Real.exp (t-|x|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [H])) (by positivity)
      _ = _ := by dsimp [C]; rw [sub_eq_add_neg,Real.exp_add t,Real.exp_add _ t]; ring
  have hf : Integrable f := by
    have h := (witness_complexMoment_line_L1 hpar ht ht' (by linarith : 0 ≤ L)
      hL' htL (y:=0) (by norm_num) s).1
    simpa [f] using h
  have htail : ‖∫ x in Ioi (T/2), f x‖ ≤ C := by
    have hdec : IntegrableOn (fun x : ℝ => C*Real.exp (-x)) (Ioi (T/2)) :=
      (integrableOn_exp_neg_Ioi (T/2)).const_mul C
    calc
      _ ≤ ∫ x in Ioi (T/2), ‖f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (T/2), C*Real.exp (-x) := by
        apply setIntegral_mono_on hf.norm.integrableOn hdec measurableSet_Ioi
        intro x hx
        have hxt : T/2 ≤ x := (mem_Ioi.mp hx).le
        simpa [abs_of_nonneg (show 0≤x by linarith)] using henv x (hxt.trans (le_abs_self x))
      _ = C*Real.exp (-T/2) := by
        rw [integral_const_mul,integral_exp_neg_Ioi]
        congr 2
        ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith : -T/2≤0)) hC
  have himg (x : ℝ) (hx : x ∈ uIoc (0:ℝ) (T/2)) : ‖f x-g x‖ ≤ 4*C := by
    have hx' : x ∈ Ioc (0:ℝ) (T/2) := by simpa [uIoc_of_le (by positivity : 0≤T/2)] using hx
    obtain ⟨hp,hm,h⟩ := periodization_exterior_images_bound f hTp hx'.1.le hx'.2 hC henv
    let a (n : ℤ) := f (x+(n:ℝ)*T)
    have hpos : Summable (fun n : ℕ => a (n:ℤ)) := by
      apply (summable_nat_add_iff (k:=1)).mp
      simpa [a] using hp
    have hneg : Summable (fun n : ℕ => a (-(n+1))) := by
      convert hm using 1
      funext n
      simp only [a,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      congr 1
      ring
    have hpos' : (∑' n : ℕ, a (n:ℤ)) =
        f x + ∑' n : ℕ, f (x+((n:ℝ)+1)*T) := by
      simpa [a] using (hpos.sum_add_tsum_nat_add 1).symm
    have hneg' : (∑' n : ℕ, a (-(n+1))) =
        ∑' n : ℕ, f (x-((n:ℝ)+1)*T) := by
      apply tsum_congr
      intro n
      simp only [a,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
      congr 1
      ring
    have he : g x = f x + (∑' n : ℕ, f (x+((n:ℝ)+1)*T)) +
          (∑' n : ℕ, f (x-((n:ℝ)+1)*T)) := by
      change ∑' n : ℤ, a n = _
      rw [tsum_of_nat_of_neg_add_one hpos hneg,hpos',hneg']
    have hD : 1/2 ≤ 1-Real.exp (-T) := by
      have h := Real.add_one_le_exp T
      rw [Real.exp_neg]
      have h' := inv_anti₀ (by norm_num : (0:ℝ)<2)
        (show 2≤Real.exp T by linarith)
      norm_num at h' ⊢
      linarith
    have he' : Real.exp (-T/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hbudget : 2*(C*Real.exp (-T/2))/(1-Real.exp (-T)) ≤ 4*C := by
      apply (div_le_iff₀ (by linarith only [hD])).mpr
      have H := mul_le_mul_of_nonneg_left he' hC
      have H' := mul_le_mul_of_nonneg_left hD (by positivity : 0≤4*C)
      nlinarith only [H,H']
    rw [he,show f x-(f x+(∑' n : ℕ, f (x+((n:ℝ)+1)*T))+
      (∑' n : ℕ, f (x-((n:ℝ)+1)*T))) =
      -((∑' n : ℕ, f (x+((n:ℝ)+1)*T))+
        (∑' n : ℕ, f (x-((n:ℝ)+1)*T))) by ring,norm_neg]
    exact h.trans hbudget
  have h := norm_halfline_sub_halfPeriod_le hTp.le hf.integrableOn hg htail himg
  change ‖(∫ x in Ioi (0:ℝ), f x)-(∫ x in (0:ℝ)..T/2, g x)‖ ≤ _
  refine h.trans ?_
  have hE : -60000+L*(t+1/4)+t ≤ L*13/4+(-60000) := by
    linarith only [hL,ht',htL,show L*(t+1/4)=L*t+L/4 by ring]
  have hC' : C ≤ 228*Real.exp (L*13/4+(-60000)) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num)
  calc
    _ ≤ 25*C := by
      have H := mul_le_mul_of_nonneg_right hT' hC
      nlinarith only [H]
    _ ≤ 25*(228*Real.exp (L*13/4+(-60000))) :=
      mul_le_mul_of_nonneg_left hC' (by norm_num)
    _ ≤ _ := by
      rw [Real.exp_add]
      calc
        _ = (25*228:ℝ)*(Real.exp (L*13/4)*Real.exp (-60000)) := by ring
        _ ≤ (10:ℝ)^9*(Real.exp (L*13/4)*Real.exp (-60000)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring

#print axioms norm_witnessComplexMoment_halfline_sub_periodized_le

end Nuttall
