import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring

namespace Nuttall

open PowerSeries
open scoped PowerSeries BigOperators

/-- Only powers less than N can contribute to a coefficient of
degree e<N of the substituted formal series. -/
theorem phiGeneral_coeff_subst_truncated (f s : ℝ⟦X⟧) (hs : s.constantCoeff=0)
    {e N : ℕ} (hN : e<N) :
    PowerSeries.coeff e (f.subst s) =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j f * PowerSeries.coeff e (s^j) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hs)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro j hj
  by_contra hn
  have H : e < j := lt_of_lt_of_le hN (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))
  obtain ⟨t,hst⟩ := PowerSeries.X_dvd_iff.mpr hs
  have hz : PowerSeries.coeff e (s^j) = 0 := by
    rw [hst,mul_pow,PowerSeries.coeff_X_pow_mul',if_neg (not_le_of_gt H)]
  exact hj (by simp [hz])

/-- Gauge multiplication gives the same triangular finite coefficient
formula, now with columns consisting of the coefficients of g*s^j. -/
theorem phiGeneral_coeff_gaugedSubst_truncated (f s g : ℝ⟦X⟧)
    (hs : s.constantCoeff=0) {e N : ℕ} (hN : e<N) :
    PowerSeries.coeff e (g*f.subst s) =
      ∑ j ∈ Finset.range N, PowerSeries.coeff j f * PowerSeries.coeff e (g*s^j) := by
  rw [PowerSeries.coeff_mul]
  calc
    _ = ∑ uv ∈ Finset.antidiagonal e, ∑ j ∈ Finset.range N,
      PowerSeries.coeff uv.1 g * (PowerSeries.coeff j f * PowerSeries.coeff uv.2 (s^j)) := by
      apply Finset.sum_congr rfl
      intro uv huv
      have hB : uv.2 < N := by
        have E := Finset.mem_antidiagonal.mp huv
        omega
      rw [phiGeneral_coeff_subst_truncated f s hs hB,Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.coeff_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro uv _
      ring

#print axioms phiGeneral_coeff_gaugedSubst_truncated

end Nuttall
