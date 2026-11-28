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
  rw [he, Complex.mul_re]
  simp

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

#print axioms iteratedDeriv_phi_eq_oscillationCoefficient_tsum
#print axioms summable_phiOscillationCoefficient_re

end Nuttall
