import Nuttall.PhiFormalBivariateDiagonalProduct
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

noncomputable section

/-- Two arbitrary univariate series, embedded in different variables,
have a coefficient equal to the product of their individual coefficients. -/
theorem phiFormal_coeff_axis_embeddings (F G : ℝ⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
      (F.subst (MvPowerSeries.X (0:Fin 2)) * G.subst (MvPowerSeries.X (1:Fin 2))) =
      PowerSeries.coeff (e 0) F * PowerSeries.coeff (e 1) G := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (single 0 (e 0), single 1 (e 1)) ?_ ?_]
  · simp [PowerSeries.coeff_subst_single]
  · intro b hb hb'
    by_contra hmul_ne_zero
    rcases ne_zero_and_ne_zero_of_mul hmul_ne_zero with ⟨h0, h1⟩
    simp only [Fin.isValue, PowerSeries.coeff_subst_single, ne_eq, ite_eq_right_iff,
      not_forall, exists_prop] at h0 h1
    apply hb'
    rw [Prod.ext_iff, ← Finset.mem_antidiagonal.mp hb, h0.1, h1.1]
    simp
  · intro he
    have he' : single 0 (e 0) + single 1 (e 1) = e := phiFormalExponentPair_eta e
    exact absurd (Finset.mem_antidiagonal.mpr he') he

/-- Gauge and powers in one variable act by their embedded product. -/
theorem phiFormal_axis_gauged_power (s g : ℝ⟦X⟧) (a : ℕ) (k : Fin 2) :
    (g*s^a).subst (MvPowerSeries.X k : MvPowerSeries (Fin 2) ℝ) =
      g.subst (MvPowerSeries.X k) * (s.subst (MvPowerSeries.X k))^a := by
  let h : PowerSeries.HasSubst (MvPowerSeries.X k : MvPowerSeries (Fin 2) ℝ) := PowerSeries.HasSubst.X k
  simp only [← PowerSeries.coe_substAlgHom h, map_mul, map_pow]

#print axioms phiFormal_coeff_axis_embeddings
#print axioms phiFormal_axis_gauged_power

end
end Nuttall
