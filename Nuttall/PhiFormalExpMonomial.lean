import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

/-- Substituting a nonconstant monomial into the formal exponential
leaves exactly one Taylor coefficient at any exponent on its ray. -/
theorem phiFormalExp_monomial_coeff {ι : Type*} [DecidableEq ι]
    (e : ι →₀ ℕ) (he : e ≠ 0) (a : ℝ) (k : ℕ) :
    MvPowerSeries.coeff (k • e)
      ((PowerSeries.exp ℝ).subst (MvPowerSeries.monomial e a)) =
      a^k / (k.factorial:ℝ) := by
  have hn : ∃ i, e i ≠ 0 := by
    by_contra! h
    apply he
    ext i
    simpa using h i
  obtain ⟨i,hi⟩ := hn
  have hki : ∀ {n : ℕ}, k • e = n • e → k = n := by
    intro n h
    have H := congrArg (fun z : ι →₀ ℕ => z i) h
    simp only [Finsupp.smul_apply,nsmul_eq_mul] at H
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) H
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.monomial he a)]
  simp_rw [MvPowerSeries.monomial_pow,MvPowerSeries.coeff_monomial]
  rw [finsum_eq_single _ k]
  · simp [PowerSeries.coeff_exp, smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro j hj
    rw [if_neg (fun H => hj (hki H).symm),smul_zero]

/-- At exponents outside the ray all coefficients vanish. -/
theorem phiFormalExp_monomial_coeff_off_ray {ι : Type*} [DecidableEq ι]
    (e d : ι →₀ ℕ) (he : e ≠ 0) (h : ∀ k : ℕ, d ≠ k • e) (a : ℝ) :
    MvPowerSeries.coeff d ((PowerSeries.exp ℝ).subst (MvPowerSeries.monomial e a)) = 0 := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.monomial he a)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  rw [MvPowerSeries.monomial_pow,MvPowerSeries.coeff_monomial,if_neg (h k),smul_zero]

#print axioms phiFormalExp_monomial_coeff
#print axioms phiFormalExp_monomial_coeff_off_ray

end Nuttall
