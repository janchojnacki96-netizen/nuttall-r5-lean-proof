import Nuttall.PhiGeneralFormalJets
import Mathlib.RingTheory.PowerSeries.Substitution

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

noncomputable section

/-- Two formal variables keep the two coefficient transformations independent. -/
def phiFormalBivariateJet (x : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  (phiFormalKernelJet x).subst ((MvPowerSeries.X (0:Fin 2) : MvPowerSeries (Fin 2) ℝ) + MvPowerSeries.X (1:Fin 2))

/-- The formal mixed coefficient with its two factorial factors is
the analytic θ-summand jet of the combined order. -/
theorem phiFormalBivariateJet_coeff (x : ℝ) (i j : ℕ) :
    (i.factorial:ℝ)*(j.factorial:ℝ) *
      MvPowerSeries.coeff (Finsupp.single (0:Fin 2) i + Finsupp.single 1 j)
        (phiFormalBivariateJet x) =
      (phiJetPolynomial (i+j)).eval x := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have h₀ : e 0 = i := by simp [e]
  have h₁ : e 1 = j := by simp [e]
  change (i.factorial:ℝ)*(j.factorial:ℝ)*MvPowerSeries.coeff e (phiFormalBivariateJet x) = _
  rw [phiFormalBivariateJet,PowerSeries.coeff_subst_X_zero_add_X_one,h₀,h₁,← mul_assoc]
  have hfac : (i.factorial:ℝ)*(j.factorial:ℝ)*((i+j).choose i:ℝ) = ((i+j).factorial:ℝ) := by
    have H := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j by omega)
    rw [show i+j-i = j by omega] at H
    have H' : i.factorial*j.factorial*(i+j).choose i = (i+j).factorial := by
      calc
        _ = (i+j).choose i*i.factorial*j.factorial := by ac_rfl
        _ = _ := H
    exact_mod_cast H'

  rw [hfac,phiFormalKernelJet_coeff]

#print axioms phiFormalBivariateJet_coeff

end
end Nuttall
