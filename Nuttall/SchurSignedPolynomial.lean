import Nuttall.SchurVWindow
import Nuttall.SchurPolynomialFeedback
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

namespace Nuttall

open Polynomial Set
open scoped Polynomial BigOperators

/-- The non-first central diagonal is an exact degree-at-most-l polynomial
in the inverse-square window coordinate. -/
noncomputable def schurSignedPolynomial (l K : ℕ) : ℝ[X] :=
  ∑ n ∈ Finset.Icc 2 K, C (Real.sqrt (n:ℝ))⁻¹ *
    (((shiftedLegendre l).map (Int.castRingHom ℝ)).comp (C (Real.log (n:ℝ))^2 * X))

theorem natDegree_schurSignedPolynomial (l K : ℕ) :
    (schurSignedPolynomial l K).natDegree ≤ l := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have hp : ((shiftedLegendre l).map (Int.castRingHom ℝ)).natDegree ≤ l :=
    natDegree_map_le.trans (natDegree_shiftedLegendre l).le
  have hq : (C (Real.log (n:ℝ))^2 * X : ℝ[X]).natDegree ≤ 1 := by
    rw [← map_pow]
    simpa only [pow_one] using natDegree_C_mul_X_pow_le ((Real.log (n:ℝ))^2) 1
  simpa only [mul_one] using Nat.mul_le_mul hp hq

theorem eval_schurSignedPolynomial (l K : ℕ) {u : ℝ} (hu : 0 < u) :
    (schurSignedPolynomial l K).eval (schurV u) =
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
        aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
  unfold schurSignedPolynomial
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [eval_mul,eval_C,eval_comp,eval_X,eval_pow,eval_map,aeval_def]
  rw [thetaKnot_div_eq_log_mul_sqrt_schurV n hu,mul_pow,Real.sq_sqrt (by unfold schurV; positivity)]
  rfl

/-- Apply the exact sample lower bound directly to the sum of Legendre
modes over an arbitrary window. -/
theorem schurSigned_lower_of_samples {l K q N : ℕ} (hl : 0 < l)
    (hq : 2 ≤ q) (hN : 0 < N) (hNn : 2*q*l ≤ N)
    {a b L U u : ℝ} (hu : 0 < u) (hv : schurV u ∈ Icc a b) (hab : a < b)
    (hs : ∀ j ≤ N,
      L ≤ (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ∧
        (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ≤ U) :
    L-5*(U-L)/(8*(q:ℝ)^2-10) ≤
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
        aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
  let t := (2*schurV u-(a+b))/(b-a)
  have ht : |t| ≤ 1 := by
    rw [abs_le]
    constructor
    · exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith only [hv.1])
    · exact (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith only [hv.2])
  have he : (a+b)/2+((b-a)/2)*t = schurV u := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  rw [← eval_schurSignedPolynomial l K hu,← he]
  exact schurPolynomial_lower_of_double_lattice hl (natDegree_schurSignedPolynomial l K)
    hq hN hNn hs ht

#print axioms natDegree_schurSignedPolynomial
#print axioms eval_schurSignedPolynomial
#print axioms schurSigned_lower_of_samples

end Nuttall
