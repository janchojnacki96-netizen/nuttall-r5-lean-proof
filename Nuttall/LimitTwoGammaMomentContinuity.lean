import Nuttall.LimitTwoGammaVandermondeIntegral
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Continuity in the nodes of the polynomial gamma integral. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set
open scoped BigOperators

noncomputable def gammaNodeMoment {p : ℕ} (n : ℕ) (u : Fin p → ℝ) : ℝ :=
  ∫ y in Ioi (0:ℝ), (∏ i : Fin p, (y-u i)) * (y^n*Real.exp (-y))

private theorem gammaPower_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
  have H := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using H

private theorem gammaPower_exact (n : ℕ) :
    (∫ y in Ioi (0:ℝ), y^n*Real.exp (-y)) = (n.factorial:ℝ) := by
  have H := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_comm] using H.symm

theorem gammaNodeMoment_eq_finset_sum {p : ℕ} (n : ℕ) (u : Fin p → ℝ) :
    gammaNodeMoment n u = ∑ s : Finset (Fin p),
      (∏ i ∈ s, (-u i)) * ((n+sᶜ.card).factorial : ℝ) := by
  have E (y : ℝ) :
      (∏ i : Fin p, (y-u i)) * (y^n*Real.exp (-y)) =
        ∑ s : Finset (Fin p), (∏ i ∈ s, (-u i)) * (y^(n+sᶜ.card)*Real.exp (-y)) := by
    simp_rw [sub_eq_neg_add]
    rw [Fintype.prod_add, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_const, pow_add]
    ring
  unfold gammaNodeMoment
  simp_rw [E]
  rw [integral_finsetSum _ (fun s _ => (gammaPower_integrable (n+sᶜ.card)).const_mul _)]
  simp_rw [integral_const_mul, gammaPower_exact]

theorem continuous_gammaNodeMoment (p n : ℕ) :
    Continuous (gammaNodeMoment (p := p) n) := by
  have E : gammaNodeMoment (p := p) n = fun u => ∑ s : Finset (Fin p),
      (∏ i ∈ s, (-u i)) * ((n+sᶜ.card).factorial : ℝ) :=
    funext (gammaNodeMoment_eq_finset_sum n)
  rw [E]
  fun_prop

#print axioms continuous_gammaNodeMoment
end Nuttall.LimitTwo
