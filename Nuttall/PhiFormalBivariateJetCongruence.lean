import Nuttall.PhiFormalBivariateNormalizedKernel
import Nuttall.PhiFormalBivariateCompactCoefficient
import Nuttall.PhiFormalBivariateGaugeSubstitution
import Nuttall.PhiFormalBivariateRectangle
import Nuttall.PhiGeneralJetChangeOfVariables

namespace Nuttall

open scoped PowerSeries BigOperators
open PowerSeries

noncomputable section

/-- The two formal gauges transform the actual all-order θ jets
to the coefficient matrix of the compact Gaussian. -/
theorem phiFormal_coeff_gauged_kernel_rows {p : ℕ} (X q : ℝ) (i j : Fin p) :
    MvPowerSeries.coeff (phiFormalExponentPair i.val j.val) (phiFormalGaugedBivariateKernel X q) =
      ∑ a : Fin p, ∑ b : Fin p,
        phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X) i a *
          phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X) j b *
          (phiJetPolynomial (a.val+b.val)).eval (q*X) := by
  let G := phiGeneralGauge X
  let s := phiGeneralLogStep
  have E : phiFormalGaugedBivariateKernel X q =
      (G.subst (MvPowerSeries.X (0:Fin 2)) * G.subst (MvPowerSeries.X (1:Fin 2))) *
        (phiFormalBivariateJet (q*X)).subst (fun k : Fin 2 => s.subst (MvPowerSeries.X k)) := by
    change _ = _ * (phiFormalBivariateJet (q*X)).subst phiBivariateLogStep
    rw [phiFormal_bivariate_jet_subst_logs]
    simp only [G,phiFormal_bivariate_gauge_axis,phiFormalGaugedBivariateKernel]
  rw [E, phiFormal_coeff_gauged_rectangle (phiFormalBivariateJet _) s G
    phiGeneralLogStep_constantCoeff i.isLt j.isLt]
  let f (a b : ℕ) :=
    (PowerSeries.coeff i.val (G*s^a)/(a.factorial:ℝ)) *
      (PowerSeries.coeff j.val (G*s^b)/(b.factorial:ℝ)) *
      (phiJetPolynomial (a+b)).eval (q*X)
  have hr : (∑ a : Fin p, ∑ b : Fin p, f a.val b.val) =
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, f a b := by
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ∑ b : Fin p, f a b.val)]
    exact Finset.sum_congr rfl (fun a _ => Fin.sum_univ_eq_sum_range (f a) p)
  change _ = (∑ a : Fin p, ∑ b : Fin p, f a.val b.val)
  rw [hr]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have K := phiFormalBivariateJet_coeff (q*X) a b
  change (a.factorial:ℝ)*(b.factorial:ℝ) *
    MvPowerSeries.coeff (phiFormalExponentPair a b) (phiFormalBivariateJet (q*X)) = _ at K
  dsimp only [f]
  rw [← K]
  have ha : (a.factorial:ℝ) ≠ 0 := by positivity
  have hb : (b.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-- Exact compact polynomial identity for any rank, also when q is zero. -/
theorem phiFormal_compactPolynomial_rows {p : ℕ} (X q : ℝ) (i j : Fin p) :
    phiCompactPolynomial X q i.val j.val =
      q * ∑ a : Fin p, ∑ b : Fin p,
        phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X) i a *
          phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X) j b *
          (phiJetPolynomial (a.val+b.val)).eval (q*X) := by
  rw [← phiFormal_coeff_gauged_kernel_rows X q i j,phiFormalGaugedBivariateKernel_eq,
    phiFormal_coeff_compactPolynomial]

#print axioms phiFormal_compactPolynomial_rows

end
end Nuttall
