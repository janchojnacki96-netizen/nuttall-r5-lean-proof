import Nuttall.MomentXiUpperZeros
import Nuttall.MomentXiNormalizedSeries
import Nuttall.MomentDeterminantBoundary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace Nuttall

open Complex
open scoped BigOperators

private theorem xiIntegralEvenCoeff_zero_pos : 0<xiIntegralEvenCoeff 0 := by
  rw [xiIntegralEvenCoeff_eq_riemannXiEvenCoefficient]
  simpa [riemannXiEvenCoefficient] using
    mul_pos (by norm_num : (0:ℝ)<8) (thetaEvenMoment_pos 0 le_rfl)

/-- Positivity of the even real series rules out a real zero of ξ
without a separate sign argument for real zeta. -/
theorem riemannXiRegularized_re_pos_at_centered_real (w : ℝ) :
    0 < (riemannXiRegularized (1/2+(w:ℂ))).re := by
  have H := hasSum_riemannXiRegularized_even_moments w
  change HasSum (fun j : ℕ => ((xiIntegralEvenCoeff j*w^(2*j):ℝ):ℂ))
    (riemannXiRegularized (1/2+(w:ℂ))) at H
  have hcSum := H.tsum_eq
  rw [← Complex.ofReal_tsum] at hcSum
  have he := congrArg Complex.re hcSum
  change ((↑(∑' j : ℕ, xiIntegralEvenCoeff j*w^(2*j)) : ℂ)).re = _ at he
  rw [Complex.ofReal_re] at he
  have H' := (Complex.summable_ofReal.mp H.summable).hasSum
  rw [he] at H'
  have h₀ (j : ℕ) : 0≤xiIntegralEvenCoeff j*w^(2*j) := by
    rw [pow_mul]
    exact mul_nonneg (xiIntegralEvenCoeff_nonneg j) (pow_nonneg (sq_nonneg _) _)
  have hc := H'.summable.sum_le_tsum ({0} : Finset ℕ) (fun j _ => h₀ j)
  rw [H'.tsum_eq] at hc
  have hm : xiIntegralEvenCoeff 0 ≤ (riemannXiRegularized (1/2+(w:ℂ))).re := by
    simpa only [Finset.sum_singleton,mul_zero,pow_zero,mul_one] using hc
  exact xiIntegralEvenCoeff_zero_pos.trans_le hm

theorem riemannXiRegularized_ne_zero_of_im_eq_zero {s : ℂ} (h : s.im=0) :
    riemannXiRegularized s≠0 := by
  have hs : s=(1/2:ℂ)+((s.re-1/2:ℝ):ℂ) := by
    apply Complex.ext
    · norm_num [Complex.add_re,Complex.div_ofNat_re]
    · simpa [Complex.add_im,Complex.div_ofNat_im] using h
  rw [hs]
  intro hz
  have H := riemannXiRegularized_re_pos_at_centered_real (s.re-1/2)
  rw [hz,Complex.zero_re] at H
  exact lt_irrefl 0 H

theorem riemannXiRegularized_ne_zero_of_one_le_re {s : ℂ} (h : (1:ℝ) ≤ Complex.re s) :
    riemannXiRegularized s≠0 := by
  by_cases hs : s=1
  · rw [hs]
    norm_num [riemannXiRegularized]
  · have h₀ : s≠0 := by
      intro hz
      rw [hz,Complex.zero_re] at h
      norm_num at h
    have hc : completedRiemannZeta s≠0 := by
      intro hz
      exact riemannZeta_ne_zero_of_one_le_re h
        (by rw [riemannZeta_def_of_ne_zero h₀,hz,zero_div])
    rw [riemannXiRegularized_eq_completed _ h₀ hs]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr hs)) hc) (by norm_num)

theorem riemannXiRegularized_zero_re_mem_open_strip {s : ℂ}
    (h : riemannXiRegularized s=0) : 0<s.re ∧ s.re<1 := by
  refine ⟨?_,lt_of_not_ge (fun H => riemannXiRegularized_ne_zero_of_one_le_re H h)⟩
  apply lt_of_not_ge
  intro H
  have H' : 1≤(1-s).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith only [H]
  exact riemannXiRegularized_ne_zero_of_one_le_re H' (by rwa [riemannXiRegularized_one_sub])

/-- Every zero of the squared entire series is the centered square of
an actual zero in the upper half of the open critical strip. -/
theorem xiIntegralSquaredSeries_zeros_eq_image :
    {z | xiIntegralSquaredSeries.sum z=0} =
      (fun s : ℂ => (s-1/2)^2) '' riemannUpperStripZeros := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0<(2:ℕ))
    let s : ℂ := 1/2+u
    have hs : riemannXiRegularized s=0 := by
      change xiIntegralSquaredSeries.sum z=0 at hz
      rwa [← hu,xiIntegralSquaredSeries_eq_centered] at hz
    have hi : s.im≠0 := fun h => riemannXiRegularized_ne_zero_of_im_eq_zero h hs
    have chooseUpper (v : ℂ) (hv : riemannXiRegularized v=0) (hV : 0<v.im)
        (he : (v-1/2)^2=z) :
        z∈(fun s : ℂ => (s-1/2)^2) '' riemannUpperStripZeros := by
      obtain ⟨h₀,h₁⟩ := riemannXiRegularized_zero_re_mem_open_strip hv
      exact ⟨v,⟨h₀,h₁,hV,(riemannXiRegularized_eq_zero_iff_riemannZeta h₀ h₁).mp hv⟩,he⟩
    rcases lt_or_gt_of_ne hi with hneg|hpos
    · refine chooseUpper (1-s) (by rwa [riemannXiRegularized_one_sub]) ?_ ?_
      · simpa only [Complex.sub_im,Complex.one_im,zero_sub,neg_pos] using hneg
      · rw [show (1-s)-(1/2:ℂ) = -u by dsimp [s]; ring,even_two.neg_pow,hu]
    · exact chooseUpper s hs hpos (by rw [show s-(1/2:ℂ)=u by dsimp [s]; ring,hu])
  · rintro ⟨s,⟨h₀,h₁,_,hs⟩,rfl⟩
    exact (xiIntegralSquaredSeries_eq_zero_iff_riemannZeta h₀ h₁).mpr hs

#print axioms xiIntegralSquaredSeries_zeros_eq_image

end Nuttall
