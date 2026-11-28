import Nuttall.PhiComplexJets
import Nuttall.PhiOscillationCoefficients

namespace Nuttall

open scoped ContDiff

/-- Restrict the holomorphic summand and each of its derivatives to the real axis. -/
private theorem iteratedDeriv_phiSummand_eq_complex_re (k n : ℕ) (t : ℝ) :
    iteratedDeriv k (W5.phiSummand n) t =
      (iteratedDeriv k (phiComplexSummand n) (t:ℂ)).re := by
  let f := phiComplexSummand n
  have hreal (x : ℝ) : f (x:ℂ) = (W5.phiSummand n x : ℂ) := by
    rw [W5.phiSummand_factor]
    unfold f phiComplexSummand phiComplexCoordinate
    push_cast
    rw [show (5:ℂ)*(x:ℂ) = (x:ℂ)+4*(x:ℂ) by ring, Complex.exp_add]
    ring
  have hbase : W5.phiSummand n = fun x : ℝ => (f (x:ℂ)).re :=
    funext (fun x => by rw [hreal, Complex.ofReal_re])
  have hsmooth : ContDiff ℂ ∞ f := by
    unfold f phiComplexSummand phiComplexCoordinate
    fun_prop
  rw [hbase]
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hdiff := (contDiff_iff_iteratedDeriv.mp hsmooth).2 k (by simp)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hdiff (t:ℂ)).hasDerivAt.comp_ofReal)).deriv

/-- The coefficient of a single shifted theta term with its common
positive real prefactor removed. Both formulas hold at all real arguments. -/
theorem iteratedDeriv_phiSummand_eq_oscillationCoefficient (k n : ℕ) (t : ℝ) :
    iteratedDeriv k (W5.phiSummand n) t =
      (4:ℝ)^k * (k.factorial:ℝ) * Real.exp t *
        (phiOscillationCoefficient k (phiComplexCoordinate n (t:ℂ))).re := by
  rw [iteratedDeriv_phiSummand_eq_complex_re, iteratedDeriv_phiComplexSummand_eq_oscillationCoefficient]
  have he : (4:ℂ)^k * (k.factorial:ℂ) * Complex.exp (t:ℂ) =
      (((4:ℝ)^k * (k.factorial:ℝ) * Real.exp t : ℝ):ℂ) := by
    simp
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact coefficient expansion in §3.1 of the preprint. The nth complex
parameter is π n² exp(4t), which is k times the preprint's parameter a_n. -/
theorem iteratedDeriv_phi_eq_oscillationCoefficient_tsum (k : ℕ) (t : ℝ) :
    iteratedDeriv k W5.Phi t =
      (4:ℝ)^k * (k.factorial:ℝ) * Real.exp t *
        ∑' n : ℕ, (phiOscillationCoefficient k (phiComplexCoordinate n (t:ℂ))).re := by
  rw [iteratedDeriv_phi_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← iteratedDeriv_phiSummand_eq_auxiliary, iteratedDeriv_phiSummand_eq_oscillationCoefficient]

/-- The coefficient series is absolutely summable, so its competitors
can be bounded after removing a selected term. -/
theorem summable_phiOscillationCoefficient_re (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => (phiOscillationCoefficient k (phiComplexCoordinate n (t:ℂ))).re) := by
  have h := auxiliaryWeightedSummand_summable (phiJetPolynomial k) t
  simp_rw [← iteratedDeriv_phiSummand_eq_auxiliary, iteratedDeriv_phiSummand_eq_oscillationCoefficient] at h
  have hn : (4:ℝ)^k * (k.factorial:ℝ) * Real.exp t ≠ 0 := by positivity
  exact (summable_mul_left_iff hn).mp h

private theorem mul_tsum_pos_of_dominant_term {ι : Type*} [DecidableEq ι]
    {f : ι → ℝ} (habs : Summable (fun j => ‖f j‖)) (n : ι)
    (hn : (∑' j : {j // j ∉ ({n}:Finset ι)}, ‖f j.val‖) < |f n|) :
    f n * (∑' j, f j) > 0 := by
  have hf : Summable f := habs.of_norm
  let T := ∑' j : {j // j ∉ ({n}:Finset ι)}, f j.val
  have hsum : (∑' j, f j) = f n + T := by
    simpa only [Finset.sum_singleton, T] using
      (hf.sum_add_tsum_subtype_compl ({n}:Finset ι)).symm
  have hnorm : |T| < |f n| := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm (habs.subtype _)).trans_lt hn
  rw [hsum]
  rcases le_or_gt 0 (f n) with hp | hm
  · rw [abs_of_nonneg hp] at hnorm
    have hT := abs_lt.mp hnorm
    exact mul_pos (by linarith only [abs_nonneg T, hnorm]) (by linarith only [hT.1])
  · rw [abs_of_neg hm] at hnorm
    exact mul_pos_of_neg_of_neg hm (by linarith only [(abs_lt.mp hnorm).2])


/-- If the absolute sum of the competing real coefficients is smaller
than the selected term, the full derivative has that term's strict sign. -/
theorem phiOscillation_dominant_term_sign (k n : ℕ) (t : ℝ) :
    let f (j : ℕ) := (phiOscillationCoefficient k (phiComplexCoordinate j (t:ℂ))).re
    (∑' j : {j // j ∉ ({n}:Finset ℕ)}, ‖f j.val‖) < |f n| →
      0 < f n * iteratedDeriv k W5.Phi t := by
  intro f hn
  have hf : Summable (fun j => ‖f j‖) := by
    simpa only [Real.norm_eq_abs] using (summable_phiOscillationCoefficient_re k t).abs
  have hsign := mul_tsum_pos_of_dominant_term hf n hn
  have hpos : 0 < (4:ℝ)^k * (k.factorial:ℝ) * Real.exp t := by positivity
  rw [iteratedDeriv_phi_eq_oscillationCoefficient_tsum]
  change 0 < f n * ((4:ℝ)^k * (k.factorial:ℝ) * Real.exp t * ∑' j, f j)
  rw [← mul_assoc, mul_comm (f n), mul_assoc]
  exact mul_pos hpos hsign

#print axioms iteratedDeriv_phi_eq_oscillationCoefficient_tsum
#print axioms phiOscillation_dominant_term_sign
#print axioms summable_phiOscillationCoefficient_re

end Nuttall
